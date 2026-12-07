"""Polynomial arithmetic for the rank-crossing proof. Helpers use exact ER steps."""
from itertools import product
from transfer import Proof, TRUE, FALSE, neg, same, clause, grid, forward, backward, make_projections, close_row, replay


def mp(p,g,ants,out):
    """Under g, apply a known (at most ternary) implication to its antecedents."""
    rest=[neg(x) for x in ants]+[out]
    for a in ants:
        if p.lookup(clause([neg(g),out])) is not None or clause([neg(g),out]) is None: return
        # Remove exactly one occurrence in a specialized template. p.step handles contractions.
        p.step(rest,[neg(g),a],neg(a))
        rest=[z for z in rest if not same(z,neg(a))]+[neg(g)]
    assert clause([neg(g),out]) is None or p.lookup(clause([neg(g),out])) is not None,(g,ants,out)


def unpack(p,g,a,b,z):
    """From (g AND a) -> b recover g,a -> b."""
    p.step([neg(g),neg(a),z],[neg(z),b],z)


def lift_and(p,g,a,b,c,d):
    """g entails (a->c) and (b->d). Transport through an AND."""
    z,y=p.AND(a,b),p.AND(c,d)
    goal=[neg(g),neg(z),y]
    if clause(goal) is None or p.lookup(clause(goal)) is not None: return
    if p.mixed:
        p.step([neg(g),neg(a),c],[neg(z),a],neg(a))
        p.step([neg(g),neg(b),d],[neg(z),b],neg(b))
        p.step([neg(c),neg(d),y],[neg(g),neg(z),c],neg(c))
        p.step([neg(d),y,neg(g),neg(z)],[neg(g),neg(z),d],neg(d))
        return
    h=p.AND(g,z)
    mp(p,h,[z],a)
    mp(p,h,[z],b)
    mp(p,h,[g,a],c)
    mp(p,h,[g,b],d)
    mp(p,h,[c,d],y)
    unpack(p,g,z,y,h)


from oddmerge import network as sort_net, prove_sorted as sorted_proof


def transport(p,g,na,nb,both=True):
    for (a,b,h,l),(c,d,z,w) in zip(na[1],nb[1]):
        lift_and(p,g,a,b,c,d)
        lift_and(p,g,neg(c),neg(d),neg(a),neg(b))
        if both:
            lift_and(p,g,c,d,a,b)
            lift_and(p,g,neg(a),neg(b),neg(c),neg(d))


def eq_back(p,na,nb):
    for (a,b,h,l),(c,d,z,w) in reversed(list(zip(na[1],nb[1]))):
        # a<=c and b<=d. If maxima and minima match, c<=a and d<=b.
        # Factor the two common sorted boundary clauses before choosing a lane.
        p.step([neg(z),h],[neg(h),a,b],h)
        p.step([neg(c),neg(d),w],[neg(w),l],w)
        for aa,bb,cc,dd in [(a,b,c,d),(b,a,d,c)]:
            goal=clause([neg(cc),aa])
            if goal is None or p.lookup(goal) is not None: continue
            p.step([neg(cc),z],[neg(z),aa,bb],z)
            p.step([neg(cc),aa,bb],[neg(bb),dd],bb)
            p.step([neg(cc),aa,dd],[neg(cc),neg(dd),l],dd)
            p.step([neg(cc),aa,l],[neg(l),aa],l)


def threshold(v,i):
    return TRUE if i<=0 else FALSE if i>len(v) else v[i-1]


def looked_up(p,selectors,paths,lookup):
    # Each prefix history is separately certified to imply the selected value.
    def tree(bits):
        if len(bits)==len(selectors): return lookup[bits]
        a,b=tree(bits+(0,)),tree(bits+(1,))
        s=selectors[len(bits)]
        z=p.mux(s,a,b)
        make_projections(p,s,a,b)
        for side,y,bit in [(neg(s),a,0),(s,b,1)]:
            for full,(h,_) in paths.items():
                if full[:len(bits)+1]!=bits+(bit,): continue
                base=lookup[full]
                for sig in [False,True]:
                    old=neg(base) if sig else base
                    mid=neg(y) if sig else y
                    new=neg(z) if sig else z
                    goal=clause([neg(h),neg(old),new])
                    if goal is None or p.lookup(goal) is not None: continue
                    p.step([neg(side),neg(mid),new],[neg(h),side],neg(side))
                    p.step([neg(h),neg(mid),new],[neg(h),neg(old),mid],neg(mid))
        return z
    return tree(())


def close_cover(p,history,selectors,leaf_target):
    """Fold clauses (history -> one literal) to a root unit."""
    for d in range(len(selectors)-1,-1,-1):
        for bits in product((0,1),repeat=d):
            g=history[bits]
            a,b=history[bits+(0,)],history[bits+(1,)]
            s=selectors[d]
            p.step([a,neg(g),s],[neg(a),leaf_target],a)
            p.step([b,neg(g),neg(s)],[neg(b),leaf_target],b)
            p.step([neg(g),s,leaf_target],[neg(g),neg(s),leaf_target],s)


def ordered_multiplexers(p,old,k,s):
    """The two data inputs of every structural selector satisfy a -> b."""
    new=[[] for _ in range(k+1)]
    for col in zip(*old):
        mid=col[k]
        for i in range(k-2,-1,-1):
            p.step([neg(col[i]),col[i+1]],[neg(col[i+1]),mid],col[i+1])
        for i in range(k+2,len(col)):
            p.step([neg(mid),col[i-1]],[neg(col[i-1]),col[i]],col[i-1])
        for i,(a,b) in enumerate(zip(col,col[k:])):
            p.step([neg(a),mid],[neg(mid),b],mid)
            t=p.AND(s,b)
            z=p.OR(a,t)
            new[i].append(z)
            # a -> z comes directly from the OR definition.
            p.step([neg(z),a,t],[neg(t),s],t)
            p.step([neg(s),neg(b),t],[neg(t),z],t)
            p.step([neg(z),a,t],[neg(t),b],t)
            p.step([neg(z),a,b],[neg(a),b],a)
    return new


def build_rank(n, mixed=True, peel=True):
    from collections import Counter
    p=Proof()
    p.mixed=mixed
    original,x,horiz=grid(p,n)
    active_rows=n if peel and n>=2 and (n & (n-1))==0 else n+1
    old=original[:active_rows+1]
    paths={(): (TRUE,list(range(active_rows+1)))}
    history={():TRUE}
    nets={}
    def net(row):
        key=tuple((type(x),x) for x in row)
        if key not in nets: nets[key]=sort_net(p,row)
        return nets[key]
    if active_rows==n:
        # The last original row places a pigeon, so its upper boundary
        # cannot be all ones. Read its minimum from the sorting circuit.
        bottom_net=net(original[n])
        minimum=threshold(bottom_net[0],n)
        # At a power of two the minimum is the bottom AND of both
        # half minima. Propagate its unit assumption down the AND tree.
        todo=[minimum]
        while todo:
            q=todo.pop()
            if q not in p.gate_inputs: continue
            for child in p.gate_inputs[q]:
                mp(p,minimum,[q],child)
                todo.append(child)
        for j,val in enumerate(original[n]):
            mp(p,minimum,[val],neg(x[n][j]))
            p.step([neg(minimum),neg(x[n][j])],[neg(horiz[n][j]),x[n][j],horiz[n][j+1]],neg(x[n][j]))
            p.step([neg(minimum),horiz[n][j]],[neg(minimum),neg(horiz[n][j]),horiz[n][j+1]],horiz[n][j])
    hist=[]
    selectors=[]
    phases=Counter(initial_boundary=p.resolutions)
    while len(old)>2:
        before=p.resolutions
        m=len(old)-1
        pad=bool(m%2)
        if pad: old=old+[old[-1]]
        k=(len(old)-1)//2
        mnet=net(old[k])
        lookup={b:threshold(mnet[0],(v+[v[-1]] if pad else v)[k]) for b,(g,v) in paths.items()}
        s=looked_up(p,selectors,paths,lookup)
        mid=p.resolutions
        new=ordered_multiplexers(p,old,k,s)
        for i in range(k):
            for j in range(n): forward(p,s,new[i][j],new[i+1][j],old[i][j],old[i+1][j],old[i+k][j],old[i+k+1][j])
        phases['forward_and_projection']+=p.resolutions-mid
        nxt={}
        for bits,(g,vs) in paths.items():
            v=vs+[vs[-1]] if pad else vs
            for bit in (0,1):
                side=s if bit else neg(s)
                child=p.AND(g,side)
                key=bits+(bit,)
                history[key]=child
                for y,sign in zip(selectors,bits):
                    mp(p,child,[g],y if sign else neg(y))
                middle=lookup[bits]
                mp(p,child,[g,side],middle if bit else neg(middle))
                a,b=(k,len(v)-1) if bit else (0,k)
                nxt[key]=(child,v[a:b+1])
        hist.append((old,new,s,m))
        selectors.append(s)
        paths=nxt
        old=new
        phases['rank_selection']+=p.resolutions-before
    phases['rank_selection']-=phases['forward_and_projection']
    before=p.resolutions
    u,d=net(old[0]),net(old[-1])
    # The selected top only increases and the selected bottom only decreases.
    # Once a midpoint replaces an endpoint its favorable rank implication
    # survives every later choice without another selector guard.
    for is_top,terminal in [(True,u),(False,d)]:
        sign=1 if is_top else 0
        pos=0 if is_top else -1
        signed=(lambda v:v) if is_top else neg
        final_bits=old[pos]
        for t in range(len(hist)-1,-1,-1):
            prior,new,s,_=hist[t]
            k=(len(prior)-1)//2
            chosen=s if is_top else neg(s)
            for previous,midpoint,after,final in zip(prior[pos],prior[k],new[pos],final_bits):
                a,b,c,f=map(signed,(previous,midpoint,after,final))
                p.step([neg(chosen),neg(b),c],[neg(c),f],c)
                p.step([neg(a),c],[neg(c),f],c)
            srcnet=net(prior[k])
            if is_top:
                transport(p,chosen,srcnet,terminal,both=False)
            else:
                transport(p,chosen,terminal,srcnet,both=False)
            for bits,(g,pair) in paths.items():
                if bits[t]!=sign or sign in bits[t+1:]: continue
                for l in range(len(bits),t+1,-1):
                    mp(p,g,[history[bits[:l]]],history[bits[:l-1]])
                rank=pair[pos]
                a=signed(threshold(srcnet[0],rank))
                b=signed(threshold(terminal[0],rank))
                mp(p,g,[history[bits[:t+1]]],a)
                mp(p,g,[chosen,a],b)
        if not is_top and active_rows==n:
            transport(p,TRUE,d,bottom_net,both=False)
            p.step([neg(threshold(d[0],n)),minimum],[neg(minimum)],minimum)
    sorted_proof(p,u)
    sorted_proof(p,d)
    transport(p,TRUE,u,d,both=False)
    U=lambda k: threshold(u[0],k)
    D=lambda k: threshold(d[0],k)
    rows={}
    for bits,(g,(a,b)) in paths.items():
        if a==b:
            mp(p,g,[U(a)],D(a))
            p.step([neg(g),D(a)],[neg(g),neg(D(a))],D(a))
        else:
            assert b==a+1 and b not in rows
            rows[b]=g
    m=active_rows
    assert len(rows)==m
    pref=[FALSE]
    for i in range(1,m+1): pref.append(p.OR(pref[-1],rows[i]))
    for i in range(m,0,-1):
        mp(p,rows[i],[pref[i]],pref[m])
        mp(p,pref[i-1],[pref[i]],pref[m])
    close_cover(p,history,selectors,pref[m])
    for k in range(1,m+1):
        if k>1: mp(p,pref[k-1],[neg(D(k-1))],neg(D(k)))
        p.step([neg(pref[k]),pref[k-1],rows[k]],[neg(rows[k]),neg(D(k))],rows[k])
        p.step([neg(pref[k]),pref[k-1],neg(D(k))],[neg(pref[k-1]),neg(D(k))],pref[k-1])
    if m==n:
        p.step([pref[m]],[neg(pref[m]),neg(D(m))],pref[m])
        # Initialize the reverse scan at its top rank.
        # pref[m] is already a unit, hence subsumes pref[m] OR U(m).
    for k in range(m-1,0,-1):
        p.step([pref[k+1],U(k+1)],[neg(U(k+1)),U(k)],U(k+1))
        p.step([pref[k+1],U(k)],[neg(pref[k+1]),pref[k],rows[k+1]],pref[k+1])
        p.step([pref[k],rows[k+1],U(k)],[neg(rows[k+1]),U(k)],rows[k+1])
        p.step([pref[k],U(k)],[neg(pref[k]),neg(D(k))],pref[k])
    eq_back(p,u,d)
    phases['terminal_rank']+=p.resolutions-before
    before=p.resolutions
    levels=list(reversed(hist))

    def reject_padding(guard, suffix):
        # A matching forward history was refuted by the endpoint rank test.
        for bits,(history_guard,_) in paths.items():
            for actual,(requested,lit) in zip(bits[-len(suffix):],suffix):
                if actual!=requested:
                    p.step([neg(history_guard),neg(lit)],[neg(guard),lit],neg(lit))
                    break
            else:
                target=clause([neg(history_guard)])
                assert target is None or p.lookup(target) is not None
        close_cover(p,history,selectors,neg(guard))

    def visit(level,index,guard,suffix):
        if level==len(levels):
            close_row(p,guard,original[index],original[index+1],x[index],horiz[index])
            return
        prior,new,selector,size=levels[level]
        half=len(new)-1
        left=p.AND(guard,neg(selector))
        for _,lit in suffix:
            mp(p,left,[guard],lit)
        for branch,side,child in ((0,neg(selector),left),(1,selector,guard)):
            if branch==1:
                # The complete left subtree has already derived not left.
                p.step([left,neg(guard),selector],[neg(left)],left)
            row=index+branch*half
            child_suffix=((branch,side),)+suffix
            if row>=size:
                reject_padding(child,child_suffix)
            else:
                for j in range(n):
                    backward(p,guard,side,child,new[index][j],new[index+1][j],
                             prior[row][j],prior[row+1][j])
                visit(level+1,row,child,child_suffix)
        target=clause([neg(guard)])
        assert target is None or p.lookup(target) is not None

    visit(0,0,TRUE,())
    phases['backward_and_closure']=p.resolutions-before
    assert sum(phases.values())==p.resolutions
    return p,phases


if __name__=='__main__':
    import argparse,json
    ap=argparse.ArgumentParser()
    ap.add_argument('n',type=int)
    ap.add_argument('--trace')
    a=ap.parse_args()
    if a.n<1: ap.error('n must be positive')
    p,ph=build_rank(a.n)
    c=replay(p.events,a.n,False)
    if a.trace:
        with open(a.trace,'w') as f: json.dump(p.events,f,separators=(',',':'))
    print(json.dumps(dict(n=a.n,R=c['r'],E=c['e'],input=c['i'],premises=c['p'],width=max(map(len,p.ids)),phases=ph)))
