"""Exact binary ER certificates for the chain/Sinz pigeonhole formula."""
import argparse
import itertools
import json
from collections import Counter

TRUE, FALSE = True, False


def neg(a):
    return not a if type(a) is bool else -a


def clause(literals):
    if any(x is TRUE for x in literals):
        return None
    c = frozenset(x for x in literals if x is not FALSE)
    return None if any(-x in c for x in c) else c


class Proof:
    def __init__(self):
        self.variables = 0
        self.events = []
        self.lines = [None]
        self.ids = {}
        self.interface = set()
        self.inputs = 0
        self.extensions = 0
        self.resolutions = 0
        self.gates = {}
        self.gate_inputs = {}
        self.definitions = set()
        self.mixed = False

    def var(self):
        self.variables += 1
        return self.variables

    def put(self, c):
        assert c is not None
        if c not in self.ids:
            self.ids[c] = len(self.lines)
            self.lines.append(c)
        return self.ids[c]

    def input(self, *lits):
        c = clause(lits)
        if c is not None:
            self.events.append(('i', sorted(c)))
            self.inputs += 1
            self.put(c)

    def premise(self, *lits):
        c = clause(lits)
        if c is not None and c not in self.ids:
            self.events.append(('p', sorted(c)))
            self.interface.add(c)
            self.put(c)

    def AND(self, a, b):
        if a is FALSE or b is FALSE or a == neg(b) and type(a) is type(b):
            return FALSE
        if a is TRUE: return b
        if b is TRUE or a == b: return a
        key = tuple(sorted((a, b)))
        if key in self.gates:
            return self.gates[key]
        v = self.var()
        self.gates[key] = v
        self.gate_inputs[v] = (a, b)
        self.extensions += 1
        self.events.append(('e', v, a, b))
        for lits in [(-v, a), (-v, b), (v, -a, -b)]:
            self.definitions.add(clause(lits))
            self.put(clause(lits))
        return v

    def OR(self, a, b):
        return neg(self.AND(neg(a), neg(b)))

    def lookup(self, c):
        if c is None: return None
        if c in self.ids: return c
        for size in range(len(c)):
            for part in itertools.combinations(c, size):
                sub = frozenset(part)
                if sub in self.ids: return sub
        return None

    def step(self, left, right, pivot):
        target = clause([x for x in left if not same(x, pivot)] +
                        [x for x in right if not same(x, neg(pivot))])
        if target is None or self.lookup(target) is not None: return
        c, d = self.lookup(clause(left)), self.lookup(clause(right))
        assert c is not None and d is not None, (left,right,pivot,target)
        assert type(pivot) is int and pivot in c and -pivot in d
        actual = (c - {pivot}) | (d - {-pivot})
        assert actual <= target
        assert len(actual) <= 3 or (self.mixed and len(actual) <= 5 and
                                   (c in self.definitions or d in self.definitions))
        self.events.append(('r', self.ids[c], self.ids[d], pivot))
        self.resolutions += 1
        self.put(actual)

    def mux(self, s, b0, b1):
        if same(b0, b1): return b0
        return self.OR(self.AND(neg(s), b0), self.AND(s, b1))

    def projections(self, s, b0, b1):
        v = self.mux(s, b0, b1)
        if same(b0, b1): return
        for guard, x, y in [(s, b1, b0), (neg(s), b0, b1)]:
            t, w = self.AND(guard, x), self.AND(neg(guard), y)
            self.step([neg(guard), neg(x), t], [neg(t), v], t)
            self.step([neg(v), t, w], [neg(w), neg(guard)], w)
            self.step([neg(guard), neg(v), t], [neg(t), x], t)


def same(a, b):
    return type(a) is type(b) and a == b


def all_bits(p, n):
    return [p.var() for _ in range(n)]


def grid(p, n):
    m = n + 1
    v = [[FALSE] * n] + [all_bits(p, n) for _ in range(m - 1)] + [[TRUE] * n]
    x = [all_bits(p, n) for _ in range(m)]
    h = [[TRUE] + all_bits(p, n - 1) + [FALSE] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            u, d, a = v[i][j], v[i + 1][j], x[i][j]
            p.input(neg(u), d)
            p.input(-a, d)
            p.input(-a, neg(u))
            p.input(neg(h[i][j]), a, h[i][j+1])
    assert p.inputs == 4*n*n
    return v, x, h


def exact_step(p, left, right, pivot, goal, scope):
    target = clause(goal)
    if target is None or p.lookup(target) is not None: return
    p.step(left, right, pivot)
    assert p.lookup(target) is not None

def forward(p, s, u, d, u0, d0, u1, d1):
    pool = [s,u,d,u0,d0,u1,d1]
    for a,b,c in [(neg(s),u0,d0),(s,u1,d1)]:
        exact_step(p,[neg(a),neg(u),b],[neg(b),c],b,[neg(a),neg(u),c],pool)
        exact_step(p,[neg(a),neg(u),c],[neg(a),neg(c),d],c,[neg(a),neg(u),d],pool)
    exact_step(p,[s,neg(u),d],[neg(s),neg(u),d],s,[neg(u),d],pool)


def backward(p, parent, side, guard, u, d, a, b):
    pool = [parent,side,guard,u,d,a,b]
    m = neg(guard)
    for left,right,t,goal in [
        ([m,parent],[neg(parent),neg(d),u],parent,[m,neg(d),u]),
        ([m,side],[neg(side),neg(b),d],side,[m,neg(b),d]),
        ([m,side],[neg(side),neg(u),a],side,[m,neg(u),a]),
        ([m,neg(b),d],[m,neg(d),u],d,[m,neg(b),u]),
        ([m,neg(b),u],[m,neg(u),a],u,[m,neg(b),a])]:
        exact_step(p,left,right,t,goal,pool)


def make_projections(p,s,a,b):
    if not same(a,b):
        p.projections(s,a,b)


def close_row(p,g,vs,ds,xs,hs):
    for u,d,x,l,r in zip(vs,ds,xs,hs,hs[1:]):
        ng=neg(g)
        p.step([ng,neg(d),u],[-x,d],neg(d))
        p.step([ng,-x,u],[-x,neg(u)],u)
        p.step([ng,-x],[neg(l),x,r],-x)
        p.step([ng,l],[ng,neg(l),r],l)


def build(n):
    """Structural replay with explicitly declared terminal and dummy premises."""
    p=Proof()
    original,x,h=grid(p,n)
    old=original
    hist=[]
    phase=Counter()
    while len(old)>2:
        m=len(old)-1
        if m%2: old=old+[old[-1]]
        k=(len(old)-1)//2
        s=p.var()
        from rank import ordered_multiplexers
        start=p.resolutions
        new=ordered_multiplexers(p,old,k,s)
        phase['order_and_projections']+=p.resolutions-start
        start=p.resolutions
        for i in range(k):
            for j in range(n):
                forward(p,s,new[i][j],new[i+1][j],old[i][j],old[i+1][j],old[k+i][j],old[k+i+1][j])
        phase['forward']+=p.resolutions-start
        hist.append((old,new,s,m))
        old=new
    for u,d in zip(*old): p.premise(neg(d),u)
    parents=[TRUE]
    rev=[]
    for prior,new,s,m in reversed(hist):
        k=len(parents)
        children=[p.AND(g,side) for side in (neg(s),s) for g in parents]
        if m<2*k: p.premise(neg(children[-1]))
        start=p.resolutions
        for i in range(m):
            r=i%k
            side=s if i>=k else neg(s)
            for j in range(n):
                backward(p,parents[r],side,children[i],new[r][j],new[r+1][j],prior[i][j],prior[i+1][j])
        phase['backward']+=p.resolutions-start
        rev.append((parents,children,s))
        parents=children[:m]
    start=p.resolutions
    for i,g in enumerate(parents): close_row(p,g,original[i],original[i+1],x[i],h[i])
    phase['row_closure']+=p.resolutions-start
    start=p.resolutions
    for parents,children,s in reversed(rev):
        k=len(parents)
        for i,g in enumerate(parents):
            l,r=children[i],children[i+k]
            p.step([l,neg(g),s],[neg(l)],l)
            p.step([r,neg(g),neg(s)],[neg(r)],r)
            p.step([neg(g),s],[neg(g),neg(s)],s)
    phase['guard_closure']+=p.resolutions-start
    return p,phase


def replay(events,n,structural):
    # Recreate the input encoding independently using the documented numbering.
    m=n+1
    def vert(i,j): return FALSE if i==0 else TRUE if i==m else (i-1)*n+j+1
    def x(i,j): return n*n+i*n+j+1
    def horiz(i,j): return TRUE if j==0 else FALSE if j==n else n*n+m*n+i*(n-1)+j
    expected=[]
    for i in range(m):
        for j in range(n):
            u,d,v=vert(i,j),vert(i+1,j),x(i,j)
            for z in [[neg(u),d],[-v,d],[-v,neg(u)],[neg(horiz(i,j)),v,horiz(i,j+1)]]:
                c=clause(z)
                if c is not None: expected.append(c)
    used=set()
    lines=[None]
    seen={}
    def put(c):
        if c not in seen:
            seen[c]=len(lines)
            lines.append(c)
    idx=0
    axiom=set()
    counts=Counter()
    for e in events:
        typ=e[0]
        counts[typ]+=1
        if typ=='i':
            assert len(e)==2 and all(type(x) is int and x for x in e[1])
            c=frozenset(e[1])
            assert len(c)==len(e[1]) and idx<len(expected) and c==expected[idx]
            idx+=1
            used.update(map(abs,c))
            put(c)
        elif typ=='p':
            assert structural
            c=frozenset(e[1])
            used.update(map(abs,c))
            put(c)
        elif typ=='e':
            _,v,a,b=e
            assert all(type(t) is int and t!=0 for t in (v,a,b))
            assert abs(a)!=abs(b) and v not in used and v>max(abs(a),abs(b))
            assert structural or {abs(a),abs(b)} <= used
            used.update((v,abs(a),abs(b)))
            for c in [[-v,a],[-v,b],[v,-a,-b]]:
                axiom.add(frozenset(c))
                put(frozenset(c))
        else:
            assert typ=='r'
            _,i,j,p=e
            assert all(type(t) is int for t in (i,j,p))
            assert 0<i<len(lines) and 0<j<len(lines) and p!=0
            c,d=lines[i],lines[j]
            assert p in c and -p in d
            z=(c-{p})|(d-{-p})
            assert all(-v not in z for v in z)
            assisted=(c in axiom or d in axiom)
            assert len(z)<=3 or (len(z)<=5 and assisted)
            counts['max_resolvent_width']=max(counts['max_resolvent_width'],len(z))
            if not assisted: counts['max_ordinary_width']=max(counts['max_ordinary_width'],len(z))
            if len(z)==4: counts['width_four']+=1
            put(z)
    assert idx==4*n*n and lines[-1]==frozenset()
    return counts


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('n',type=int)
    parser.add_argument('--trace',help='write the exact replayable event stream')
    args=parser.parse_args()
    if args.n<1: parser.error('n must be positive')
    p,phase=build(args.n)
    counts=replay(p.events,args.n,True)
    if args.trace:
        with open(args.trace,'w') as f: json.dump(p.events,f,separators=(',',':'))
    print(json.dumps(dict(n=args.n,mode='structural',
            input=counts['i'],premises=counts['p'],R=counts['r'],E=counts['e'],width=max(map(len,p.ids)),phases=phase)))
