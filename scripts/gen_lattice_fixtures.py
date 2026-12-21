# *///∆π°//ADBe-sign/∆π\\ *///Property of B.A.S./ Bean Applied Sciences//*
from pathlib import Path
import json
import math
import numpy as np

TERNARY_MAP = {-1: "A", 0: "D", 1: "B"}


def quantize_trit(value: float, deadband: float = 0.15, center: float = 0.0) -> dict:
    delta = float(value) - float(center)
    trit = 1 if delta > deadband else (-1 if delta < -deadband else 0)
    return {"trit": trit, "symbol": TERNARY_MAP[trit], "delta": round(delta, 6)}


def deduplicate_lattice_fixtures(path: Path) -> None:
    if not path.exists():
        return
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, list):
        return
    seen = set()
    deduped = []
    for item in data:
        if not isinstance(item, dict):
            continue
        key = (item.get("q"), item.get("seed"))
        if key not in seen:
            seen.add(key)
            deduped.append(item)
    path.write_text(json.dumps(deduped, indent=2) + "\n", encoding="utf-8")


def q_mul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return np.array([
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    ], dtype=np.float64)


def q_conj(a: np.ndarray) -> np.ndarray:
    out = a.copy()
    out[1:] = -out[1:]
    return out


def shift_coord(coord: tuple[int, int, int, int], mu: int, delta: int, L: int) -> tuple[int, int, int, int]:
    c = list(coord)
    c[mu] = (c[mu] + delta) % L
    return (c[0], c[1], c[2], c[3])


def staple_sum(links: np.ndarray, site: tuple[int, int, int, int], mu: int, L: int) -> np.ndarray:
    total = np.zeros(4, dtype=np.float64)
    x_p_mu = shift_coord(site, mu, 1, L)
    for nu in range(4):
        if nu == mu:
            continue
        x_p_nu = shift_coord(site, nu, 1, L)
        x_m_nu = shift_coord(site, nu, -1, L)
        x_p_mu_m_nu = shift_coord(x_p_mu, nu, -1, L)

        u1 = links[x_p_mu + (nu,)]
        u2 = q_conj(links[x_p_nu + (mu,)])
        u3 = q_conj(links[site + (nu,)])
        total += q_mul(q_mul(u1, u2), u3)

        v1 = q_conj(links[x_p_mu_m_nu + (nu,)])
        v2 = q_conj(links[x_m_nu + (mu,)])
        v3 = links[x_m_nu + (nu,)]
        total += q_mul(q_mul(v1, v2), v3)
    return total


def run_polyakov_fixture(
    L: int = 4,
    beta: float = 4.6,
    eps: float = 0.35,
    sweeps: int = 301,
    seed: int = 4243,
    deadband: float = 0.15,
) -> dict:
    rng = np.random.default_rng(seed)
    links = np.zeros((L, L, L, L, 4, 4), dtype=np.float64)
    links[..., 0] = 1.0
    accepted = 0
    total = (L ** 4) * 4

    for _ in range(sweeps):
        for x0 in range(L):
            for x1 in range(L):
                for x2 in range(L):
                    for x3 in range(L):
                        site = (x0, x1, x2, x3)
                        for mu in range(4):
                            old_u = links[site + (mu,)]
                            st = staple_sum(links, site, mu, L)
                            r = rng.uniform(-0.5, 0.5, size=3)
                            norm = float(np.linalg.norm(r))
                            if norm > 0.0:
                                r = (r / norm) * eps * float(rng.random())
                            a0 = math.sqrt(max(0.0, 1.0 - float(np.dot(r, r))))
                            cand = q_mul(np.array([a0, r[0], r[1], r[2]], dtype=np.float64), old_u)
                            cand_norm = float(np.linalg.norm(cand))
                            if cand_norm > 0.0:
                                cand = cand / cand_norm
                            # S_local = -beta * Re Tr(U * K^dag) ~ -2 * beta * dot(U, K)
                            dS = -2.0 * beta * float(np.dot(cand - old_u, st))
                            if dS <= 0.0 or float(rng.random()) < math.exp(-dS):
                                links[site + (mu,)] = cand
                                accepted += 1

    vals = []
    for x1, x2, x3 in np.ndindex(L, L, L):
        acc = np.array([1.0, 0.0, 0.0, 0.0], dtype=np.float64)
        for x0 in range(L):
            acc = q_mul(acc, links[x0, x1, x2, x3, 0])
        vals.append(float(acc[0]))
    arr = np.asarray(vals, dtype=np.float64)
    p_mean = float(np.mean(arr))
    p_abs = float(np.mean(np.abs(arr)))
    return {
        "L": L,
        "beta": beta,
        "eps": eps,
        "sweeps": sweeps,
        "seed": seed,
        "action": "wilson_6_staple_su2",
        "acceptance_rate": round(accepted / (sweeps * total), 4),
        "polyakov_mean": round(p_mean, 6),
        "polyakov_abs_mean": round(p_abs, 6),
        "polyakov_qutrit": quantize_trit(p_mean, deadband=deadband),
    }


def main() -> None:
    fixtures_dir = Path("fixtures")
    fixtures_dir.mkdir(exist_ok=True)
    deduplicate_lattice_fixtures(fixtures_dir / "lattice_qzk.json")
    poly_out = run_polyakov_fixture()
    (fixtures_dir / "polyakov_qutrit.json").write_text(
        json.dumps(poly_out, indent=2) + "\n", encoding="utf-8"
    )


if __name__ == "__main__":
    main()
# *///∆π°//ADBe-sign/∆π\\ *///Property of B.A.S./ Bean Applied Sciences//*
