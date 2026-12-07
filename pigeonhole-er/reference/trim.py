"""Prune a complete ER proof to the dependencies of its last (empty) clause."""
from transfer import replay


def trim(events,n):
    lines=[None]
    source=[None]
    ids={}
    defs={}
    inputs=set()
    def enter(c,i):
        if c not in ids:
            ids[c]=len(lines)
            lines.append(c)
            source.append(i)
    for i,e in enumerate(events):
        kind=e[0]
        if kind=='i':
            inputs.add(i)
            enter(frozenset(e[1]),i)
        elif kind=='e':
            _,v,a,b=e
            defs[v]=i
            for c in [(-v,a),(-v,b),(v,-a,-b)]: enter(frozenset(c),i)
        else:
            assert kind=='r'
            _,l,r,t=e
            enter((lines[l]-{t})|(lines[r]-{-t}),i)
    stack=[source[ids[frozenset()]]]
    keep=set()
    while stack:
        i=stack.pop()
        if i in keep: continue
        keep.add(i)
        e=events[i]
        if e[0]=='r': stack.extend([source[e[1]],source[e[2]]])
        if e[0]=='e': stack.extend(defs[abs(v)] for v in e[2:] if abs(v) in defs)
    assert inputs <= keep, 'a purportedly essential input was not reached'
    remap={}
    output=[]
    for i,e in enumerate(events):
        if i not in keep: continue
        if e[0]=='r':
            _,l,r,t=e
            c=(lines[l]-{t})|(lines[r]-{-t})
            output.append(('r',remap[lines[l]],remap[lines[r]],t))
            remap.setdefault(c,len(remap)+1)
        else:
            output.append(e)
            if e[0]=='i': cs=[e[1]]
            else:
                _,v,a,b=e
                cs=[(-v,a),(-v,b),(v,-a,-b)]
            for c in cs: remap.setdefault(frozenset(c),len(remap)+1)
    counts=replay(output,n,False)
    return output,counts
