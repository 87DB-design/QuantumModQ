#!/usr/bin/env python3
"""Generate deterministic SIS/LWE-style lattice QZK fixtures over ZMod q."""
import json
import random
from pathlib import Path

def mat_vec_mod(A, v, q):
    return [sum(a * x for a, x in zip(row, v)) % q for row in A]

def gen_fixture(q=3, m=4, n=6, seed=42):
    rng = random.Random(seed)
    A = [[rng.randrange(q) for _ in range(n)] for _ in range(m)]
    s = [rng.choice([-1, 0, 1]) % q for _ in range(n)]
    y = [rng.randrange(q) for _ in range(n)]
    c = rng.randrange(1, q)
    t = mat_vec_mod(A, s, q)
    w = mat_vec_mod(A, y, q)
    z = [(y[i] + c * s[i]) % q for i in range(n)]
    assert mat_vec_mod(A, z, q) == [(w[i] + c * t[i]) % q for i in range(m)]
    return {
        "q": q, "m": m, "n": n, "seed": seed,
        "A": A, "s_balanced_mod_q": s, "t": t,
        "commitW": w, "challenge": c, "respZ": z, "verified": True,
    }

if __name__ == "__main__":
    out_dir = Path("fixtures")
    out_dir.mkdir(exist_ok=True)
    fixtures = [
        gen_fixture(q=3, m=4, n=6, seed=42),
        gen_fixture(q=5, m=4, n=6, seed=99),
        gen_fixture(q=3, m=8, n=8, seed=808),
    ]
    out_path = out_dir / "lattice_qzk.json"
    out_path.write_text(json.dumps(fixtures, indent=2))
    print(f"Wrote {len(fixtures)} verified fixtures to {out_path}")
