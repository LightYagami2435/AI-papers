"""Lift an ordinary-grid trace through the specified Tovey implication rings."""
import argparse,gzip,json
from collections import Counter
from formula import grid

class Trace:
    def __init__(self):
        self.events=[];self.ids={};self.lines=[None]
    def add(self,c):
        c=frozenset(c)
        if c not in self.ids:self.ids[c]=len(self.lines);self.lines.append(c)
        return self.ids[c]
    def resolve(self,a,b,z):
        l,r=self.lines[a],self.lines[b]
        assert z in l and -z in r
        c=(l-{z})|(r-{-z})
        if c not in self.ids:
            self.events.append(('r',a,b,z));self.add(c)
        return self.ids[c]

def lift(doc,mode):
    n=doc['n'];raw,ext,edges,rings,last=grid(n,mode)
    t=Trace();old=Trace();mapped=[None];raw_id={};stats=Counter()
    high=3*n*n+n-1
    def rename(l):
        a=abs(l);z=a if a<=high else a+last-high
        return z if l>0 else -z
    for c in ext+edges:
        t.events.append(('i',sorted(c)));t.add(c)
    for idx,(_,c) in enumerate(raw):
        cur=t.ids[frozenset(ext[idx])]
        for l,h in zip(c,ext[idx]):
            if l==h:continue
            ring=rings[abs(l)];k=ring.index(abs(h));direction=1 if l>0 else -1
            while abs(h)!=abs(l):
                k=(k+direction)%4;after=direction*ring[k]
                e=t.ids[frozenset((-h,after))]
                cur=t.resolve(cur,e,h);h=after
        raw_id[frozenset(c)]=cur
    stats['restore']=sum(e[0]=='r' for e in t.events)
    for ev in doc['events']:
        typ=ev[0]
        if typ=='i':
            c=frozenset(ev[1]);assert c in raw_id
            i=old.add(c);j=raw_id[c]
            if i==len(mapped):mapped.append(j)
        elif typ=='e':
            _,v,a,b=ev
            nv,na,nb=map(rename,(v,a,b));t.events.append(('e',nv,na,nb))
            for c in ((-v,a),(-v,b),(v,-a,-b)):
                i=old.add(c);j=t.add(map(rename,c))
                if i==len(mapped):mapped.append(j)
        else:
            _,a,b,z=ev
            c=(old.lines[a]-{z})|(old.lines[b]-{-z})
            i=old.add(c);j=t.resolve(mapped[a],mapped[b],rename(z))
            if i==len(mapped):mapped.append(j)
    assert t.lines[-1]==frozenset()
    return dict(n=n,mode=mode,events=t.events),stats

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('source');ap.add_argument('output')
    ap.add_argument('--mode',choices=('grouped','alternating'),default='grouped');a=ap.parse_args()
    with gzip.open(a.source,'rt') as f:data=json.load(f)
    out,stats=lift(data,a.mode)
    with gzip.open(a.output,'wt',compresslevel=4) as f:json.dump(out,f,separators=(',',':'))
    print(out['n'],dict(stats),dict(Counter(e[0] for e in out['events'])),flush=True)
