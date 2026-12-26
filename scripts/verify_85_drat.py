"""Independent SAT cross-check of the normalized 25-point searches."""
from itertools import combinations
import os
import subprocess
from pathlib import Path
import tempfile
import time

def test(holes, folder):
    points = sorted(set(range(32)) - holes)
    # A Boolean for each pair orients it. Selecting the normal at p
    # forces p -> q whenever q lies in that plane. One normal per
    # point suffices, since extra selections only add constraints.
    arcs = {edge:i+1 for i,edge in enumerate(combinations(points,2))}
    clauses = []
    n = len(arcs)
    for p in points:
        choices = []
        for v in range(1,32):
            same = [q for q in points if q != p and ((p ^ q) & v).bit_count() % 2 == 0]
            # Use only the anchored bound, omitting the basis shortcut.
            if len(same) > 11:
                continue
            n += 1
            choices.append(n)
            for q in same:
                clauses.append([-n,arcs[p,q] if p<q else -arcs[q,p]])
        clauses.append(choices)
    cnf, proof = folder/'instance.cnf', folder/'proof.drat'
    cnf.write_text(f"p cnf {n} {len(clauses)}\n" + ''.join(' '.join(map(str,row+[0]))+'\n' for row in clauses))
    if proof.exists():
        proof.unlink()
    s = subprocess.run([os.environ.get('CADICAL','cadical'),'--binary=false',cnf,proof],capture_output=True,text=True,timeout=60)
    if s.returncode != 20 or not proof.stat().st_size:
        raise ValueError((holes,s.returncode,s.stdout[-300:]))
    t = subprocess.run([os.environ.get('DRAT_TRIM','drat-trim'),cnf,proof],capture_output=True,text=True,timeout=60)
    if t.returncode or [x.split() for x in (t.stdout+'\n'+t.stderr).splitlines() if x.split()[:1] == ['s']] != [['s','VERIFIED']]:
        raise ValueError((holes,t.stdout[-400:]))
    return proof.stat().st_size

def main():
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as folder:
        for r in (3,4,5):
            base = {0, *(1 << j for j in range(r))}
            sizes=[]
            for extra in combinations(sorted(set(range(1<<r))-base),7-len(base)):
                sizes.append(test(base|set(extra),Path(folder)))
            if len(sizes) != {3:4,4:55,5:26}[r]:
                raise ValueError((r,len(sizes)))
            print(f"Rank {r}: {len(sizes)} refutations verified, {sum(sizes)} proof bytes, elapsed {time.monotonic()-start:.1f}s",flush=True)
if __name__=='__main__':main()
