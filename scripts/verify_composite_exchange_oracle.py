#!/usr/bin/env python3
"""Check finite progression and exchange claims independently.

Default mode requires CaDiCaL and drat-trim on PATH. The explicit --core-only
mode omits the 14 SAT cases. Python 3.10 or later is required.
Author of the original oracle: Alexander Stephen Donahue.
"""
from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import tempfile
import time


def require(value: bool, message: str) -> None:
    if not value:
        raise ValueError(message)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def is_k_ap_free(k: int, S: set[int], N: int) -> bool:
    for a in range(1, N + 1):
        if a not in S:
            continue
        for d in range(1, (N - a) // (k - 1) + 1):
            if all((a + j * d) in S for j in range(k)):
                return False
    return True


def verify_primality_dichotomy() -> None:
    for k in range(2, 31):
        N = k * (k - 1)
        S = {x for x in range(1, N + 1) if x % k != 0}
        require(len(S) == (k - 1) ** 2, f"modular cardinality k={k}")
        free = is_k_ap_free(k, S, N)
        require(free == is_prime(k), f"primality k={k}")


def verify_exchange_bitmask(L: list[int]) -> tuple[int, int, int, int]:
    """Independent bitmask enumeration of (e, I_3, r_3, maxCount)."""
    n = len(L)
    pos = {v: i for i, v in enumerate(L)}
    ap_masks: list[int] = []
    for i in range(n):
        for j in range(i + 1, n):
            z = 2 * L[j] - L[i]
            if z in pos:
                k = pos[z]
                ap_masks.append((1 << i) | (1 << j) | (1 << k))
    e = len(ap_masks)
    i3 = 0
    r3 = 0
    max_cnt = 0
    for mask in range(1 << n):
        ok = True
        for am in ap_masks:
            if (mask & am) == am:
                ok = False
                break
        if ok:
            i3 += 1
            sz = mask.bit_count()
            if sz > r3:
                r3 = sz
                max_cnt = 1
            elif sz == r3:
                max_cnt += 1
    return e, i3, r3, max_cnt


def verify_parity() -> None:
    for k in range(3, 13):
        n = 2 * k - 1
        domain = set(range(1, n + 1))
        require(not is_k_ap_free(k, domain, n), f"full set k={k}")
        single = [x for x in domain if is_k_ap_free(k, domain - {x}, n)]
        require(single == ([k] if k % 2 else []), f"single deletion k={k}")
        if k % 2 == 0:
            require(is_k_ap_free(k, domain - {k-1, k}, n), f"double deletion k={k}")


def validate_drat(code: int, output: str) -> None:
    markers = [s.strip() for s in output.splitlines() if s.startswith("s ")]
    require(code == 0 and markers == ["s VERIFIED"], "DRAT check failed")


def verify_sat_rk(cadical: str, drat_trim: str, k: int, N: int, expected: int) -> float:
    """Check a SAT witness and a checked refutation for the next size."""
    def run_target(target: int, check_drat: bool) -> tuple[bool, float, bool]:
        clauses: list[list[int]] = []
        for a in range(1, N + 1):
            for d in range(1, (N - a) // (k - 1) + 1):
                clauses.append([-(a + j * d) for j in range(k)])
        M = N - target
        nxt = N + 1
        s: dict[tuple[int, int], int] = {}
        for i in range(1, N):
            for j in range(1, M + 1):
                s[(i, j)] = nxt
                nxt += 1
        for i in range(1, N + 1):
            if i < N and M >= 1:
                clauses.append([i, s[(i, 1)]])
            if 1 < i < N:
                for j in range(1, M + 1):
                    clauses.append([-s[(i - 1, j)], s[(i, j)]])
                for j in range(2, M + 1):
                    clauses.append([i, -s[(i - 1, j - 1)], s[(i, j)]])
            if i > 1 and M >= 1:
                clauses.append([i, -s[(i - 1, M)]])
        with tempfile.TemporaryDirectory() as td:
            cnf = os.path.join(td, "rk.cnf")
            drat = os.path.join(td, "rk.drat")
            with open(cnf, "w", encoding="utf-8") as f:
                f.write(f"p cnf {nxt - 1} {len(clauses)}\n")
                for c in clauses:
                    f.write(" ".join(map(str, c)) + " 0\n")
            t0 = time.perf_counter()
            args = [cadical, "--binary=false", cnf, drat] if check_drat else [cadical, cnf]
            res = subprocess.run(args, capture_output=True, text=True, check=False)
            el = time.perf_counter() - t0
            if res.returncode == 10:
                wit = {int(tok) for line in res.stdout.splitlines() if line.startswith("v ")
                       for tok in line.split()[1:] if 1 <= int(tok) <= N}
                require(len(wit) >= target and is_k_ap_free(k, wit, N), "invalid SAT witness")
                return True, el, False
            if res.returncode == 20:
                drat_ok = False
                if check_drat:
                    vr = subprocess.run([drat_trim, cnf, drat], capture_output=True, text=True, check=False)
                    validate_drat(vr.returncode, vr.stdout)
                    drat_ok = True
                return False, el, drat_ok
            raise RuntimeError(f"Unexpected CaDiCaL exit code {res.returncode}")

    sat, _, _ = run_target(expected, False)
    require(sat, f"missing SAT witness at ({k},{N})")
    sat2, el2, drat_ok = run_target(expected + 1, True)
    require(not sat2 and drat_ok, f"missing proof at ({k},{N})")
    return el2


def verify_controls() -> None:
    for code, msg in [(1, "s VERIFIED"), (0, "s VERIFIED_FAKE"),
                      (0, "s NOT VERIFIED"), (0, "s VERIFIED\ns FAILED"), (0, "")]:
        try:
            validate_drat(code, msg)
        except ValueError as exc:
            if str(exc) != "DRAT check failed":
                raise
        else:
            raise RuntimeError("invalid proof response accepted")
    validate_drat(0, "c diagnostic\ns VERIFIED\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core-only", action="store_true", help="omit the SAT/DRAT table")
    args = parser.parse_args()
    verify_controls()
    verify_parity()
    verify_primality_dichotomy()
    print("Passed five invalid-status controls, parity k=3..12, primality k=2..30.")
    L8 = [1, 2, 3, 4, 6, 7, 8, 10]
    R8 = [1, 2, 3, 4, 6, 7, 8, 9]
    L9 = [1, 2, 3, 4, 5, 7, 9, 11, 12]
    R9 = [1, 2, 3, 4, 6, 7, 9, 11, 12]
    L12 = [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15]
    R12 = [1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 15]

    cases = [
        ([0,1,2], (1,7,2,3)), ([0,1,3], (0,8,3,1)),
        (L8, (9,125,5,7)), (R8, (8,124,5,4)),
        (L9, (11,227,6,5)), (R9, (10,213,6,2)),
        (L12, (23,935,7,9)), (R12, (22,867,7,2)),
    ]
    for values, expected in cases:
        require(verify_exchange_bitmask(values) == expected, f"counts for {values}")
    require(972 * 867 < 100 * 68 * 124 < 973 * 867, "relative excess ratio")
    print("Passed eight bitmask checks and the relative-excess comparison.")

    # Verify zero cross-block 3-APs on stride-29 packing with A={0, 1, 3} (3-AP-free, d=3)
    for name, B, exp_e in [("L12", L12, 23), ("R12", R12, 22)]:
        U = sorted(29 * a + b for a in [0, 1, 3] for b in B)
        pos = set(U)
        tot_aps = sum(1 for i in range(len(U)) for j in range(i + 1, len(U)) if (2 * U[j] - U[i]) in pos)
        require(tot_aps == 3 * exp_e, f"stride-29 count {name}")
    print("[PASS] Stride-29 zero-cross-block verified on d=3 (A={0,1,3}): e(U(A,L12))=69 vs e(U(A,R12))=66.")

    if args.core_only:
        print("Core checks passed. The 14 SAT/DRAT rows were explicitly excluded.")
        return
    cadical = shutil.which("cadical")
    drat_trim = shutil.which("drat-trim")
    if not cadical or not drat_trim:
        raise SystemExit("Full replay requires cadical and drat-trim on PATH.")
    table = [
        (4, 14, 9), (4, 15, 10), (5, 22, 16), (5, 23, 16),
        (6, 32, 24), (6, 33, 25), (7, 44, 36), (7, 45, 36),
        (8, 58, 47), (8, 59, 48), (9, 74, 61), (9, 75, 62),
        (10, 92, 77), (10, 93, 78),
    ]
    for k, n, expected in table:
        elapsed = verify_sat_rk(cadical, drat_trim, k, n, expected)
        print(f"r_{k}({n}) = {expected}, SAT witness and DRAT verified, UNSAT {elapsed:.2f}s")
    print("All 14 SAT witnesses and 14 DRAT refutations verified.")


if __name__ == "__main__":
    main()
