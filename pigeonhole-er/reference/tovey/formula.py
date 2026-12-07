"""Generate the canonical labelled chain/Sinz formula and its Tovey variant."""
from collections import Counter, defaultdict

def original(n):
    if n<1:raise ValueError('at least one hole required')
    m=n+1
    def vertical(i,j):return None if i in (0,m) else (i-1)*n+j+1
    def horiz(i,j):return None if j in (0,n) else n*n+m*n+i*(n-1)+j
    rows=[]
    for i in range(m):
        for j in range(n):
            u,v=vertical(i,j),vertical(i+1,j)
            l,r=horiz(i,j),horiz(i,j+1)
            x=n*n+i*n+j+1
            if u and v:rows.append((('order',i,j),(-u,v)))
            if v:rows.append((('positive',i,j),(-x,v)))
            if u:rows.append((('negative',i,j),(-x,-u)))
            rows.append((('row',i,j),tuple(([-l] if l else [])+[x]+([r] if r else []))))
    return rows

def grid(n,mode='grouped'):
    raw=original(n)
    occurrences=defaultdict(list)
    for i,(label,c) in enumerate(raw):
        for l in c:occurrences[abs(l)].append((i,l,label[0]))
    order=('in','positive','negative','out') if mode=='grouped' else ('in','negative','positive','out')
    rings={};places={};top=max(occurrences)
    for v,occ in sorted(occurrences.items()):
        if len(occ)<=3:continue
        roles={('in' if l>0 else 'out') if label=='order' else label:i for i,l,label in occ}
        assert set(roles)==set(order)
        slots=[None]*4
        root=1 if mode=='grouped' else 2
        for k,role in enumerate(order):
            if k==root:slots[k]=v
            else:top+=1;slots[k]=top
            places[roles[role],v]=slots[k]
        rings[v]=slots
    external=[tuple((1 if l>0 else -1)*places.get((i,abs(l)),abs(l)) for l in c) for i,(_,c) in enumerate(raw)]
    edges=[(-a,b) for slots in rings.values() for a,b in zip(slots,slots[1:]+slots[:1])]
    return raw,external,edges,rings,top

def write_cnf(n,path):
    _,ext,edges,_,nv=grid(n)
    with open(path,'w') as f:
        print('p cnf',nv,len(ext)+len(edges),file=f)
        for c in ext+edges:print(*c,0,file=f)
