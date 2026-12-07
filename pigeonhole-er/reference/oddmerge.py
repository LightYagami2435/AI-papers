"""Odd-even merging and ternary ER proofs of its rank comparisons."""
from dataclasses import dataclass
from transfer import FALSE, TRUE, neg


@dataclass
class Merge:
    output: list
    start: int
    end: int
    even: object = None
    odd: object = None


def at(seq, i):
    if i < 0:
        return TRUE
    if i >= len(seq):
        return FALSE
    return seq[i]


def network(p, values):
    size = 1 << (len(values) - 1).bit_length()
    gates, merges = [], []

    def comparator(a, b):
        high, low = p.OR(a, b), p.AND(a, b)
        gates.append((a, b, high, low))
        return high, low

    def merge(a, b):
        start = len(gates)
        n = len(a)
        if n == 1:
            node = Merge(list(comparator(a[0], b[0])), start, len(gates))
        else:
            even = merge(a[::2], b[::2])
            odd = merge(a[1::2], b[1::2])
            out = [even.output[0]]
            for i in range(n - 1):
                out.extend(comparator(odd.output[i], even.output[i+1]))
            out.append(odd.output[-1])
            node = Merge(out, start, len(gates), even, odd)
        return node

    def sort(seq):
        if len(seq) == 1:
            return seq
        half = len(seq) // 2
        a, b = sort(seq[:half]), sort(seq[half:])
        node = merge(a, b)
        merges.append((node, a, b))
        return node.output

    output = sort(list(values) + [FALSE] * (size - len(values)))
    return output, gates, merges


def prove_sorted(p, net):
    from rank import lift_and, mp
    _, gates, merges = net

    def pointwise(x, y):
        # Each input of x implies the corresponding input of y.
        assert x.end-x.start == y.end-y.start
        for i,j in zip(range(x.start,x.end), range(y.start,y.end)):
            a,b,_,_ = gates[i]
            c,d,_,_ = gates[j]
            lift_and(p,TRUE,a,b,c,d)
            lift_and(p,TRUE,neg(c),neg(d),neg(a),neg(b))

    def shifted(x, y):
        # Each input at i+1 in x implies the corresponding input at i in y.
        # Prove x.output[i+2] -> y.output[i].
        if x.even is None:
            return
        pointwise(x.odd, y.even)
        shifted(x.even, y.odd)
        for i in range(len(y.output)-2):
            k=i//2
            if i%2 == 0:
                # x[2k+2] = min(E_x[k],O_x[k+1]).
                # y[2k]   = min(O_y[k],E_y[k-1]).
                lift_and(p,TRUE,at(x.odd.output,k),at(x.even.output,k+1),
                         at(y.even.output,k),at(y.odd.output,k-1))
            else:
                lift_and(p,TRUE,neg(at(y.even.output,k+1)),neg(at(y.odd.output,k)),
                         neg(at(x.odd.output,k+1)),neg(at(x.even.output,k+2)))

    def certify(node, first, second):
        if node.even is None:
            a,b,high,low=gates[node.start]
            mp(p,low,[a],high)
            return
        for seq in (first,second):
            for i in range(len(seq)-2):
                mp(p,seq[i+2],[seq[i+1]],seq[i])
        o,e=node.even,node.odd
        certify(o,first[::2],second[::2])
        certify(e,first[1::2],second[1::2])
        pointwise(e,o)
        shifted(o,e)
        for k in range(len(o.output)):
            left=at(o.output,k)
            right=at(e.output,k-1)
            a=at(o.output,k+1)
            b=at(e.output,k)
            # max(a,b) <= left and <= right.
            high=p.OR(a,b)
            for target in (left,right):
                p.step([neg(high),a,b],[neg(a),target],a)
                p.step([neg(high),b,target],[neg(b),target],b)
            mp(p,high,[left,right],p.AND(left,right))
            if k+1<len(o.output):
                mp(p,p.AND(a,b),[a],high)

    for node, first, second in merges:
        certify(node, first, second)
