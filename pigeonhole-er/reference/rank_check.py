"""Generate, trim, and replay the ordered-rank construction."""
import argparse
import gzip
import json
from rank import build_rank
from trim import trim
from transfer import replay

def run(n, strict, trace):
    proof, _ = build_rank(n, mixed=not strict)
    counts = replay(proof.events, n, False)
    if strict:
        assert counts['max_resolvent_width'] <= 3
    events, result = trim(proof.events, n)
    if trace:
        with gzip.open(trace, 'wt') as stream:
            json.dump({'n': n, 'events': events}, stream, separators=(',', ':'))
    return {'n': n, 'strict': strict, **result}

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('sizes', type=int, nargs='+')
    parser.add_argument('--strict', action='store_true')
    parser.add_argument('--trace')
    args = parser.parse_args()
    if min(args.sizes)<1 or (args.trace and len(args.sizes)!=1):
        parser.error('provide positive sizes and use a single size with --trace')
    for n in args.sizes:
        print(json.dumps(run(n,args.strict,args.trace)),flush=True)
