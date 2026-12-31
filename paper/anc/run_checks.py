"""Recompute finite inequalities and compare tables. Never runs Monte Carlo."""
import argparse
import csv
from fractions import Fraction as Q
import io
import json
import math
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")
from spec import design

HERE = Path(__file__).resolve().parent
REF = HERE / "reference"


def execute(name, folder):
    return subprocess.check_output([sys.executable, "-B", str(HERE / name)],
                                   text=True, cwd=folder)


def csv_text(rows):
    buf = io.StringIO(newline="")
    csv.writer(buf, lineterminator="\n").writerows(rows)
    return buf.getvalue()


def designs(evidence):
    inputs = [["design", "d", "N", "a", "b", "c", "A", "B", "C", "stake",
               "gap", "branch", "probability", "mean_loss", "weight", "G0", "G1"]]
    bounds = [["design", "N", "moment_hi", "endpoint_hi", "fractional_hi"]]
    names = ["binary", "exclusion", "alarm", "auxiliary", "game_audit", "auxiliary_audit"]
    for key, table in evidence.items():
        x = design(key)
        assert (x.A, x.B, x.C) == tuple(Q(table[k]) for k in ("A", "B", "C"))
        assert Q(table["minimum_factor"]) == min(x.gains) > 0
        if key == "new3":
            assert x.A == Q(1173850841, 1500000000)
        elif key == "new8":
            assert x.A == Q(30289122496741, 38700000000000)
        if x.d == 3 and key != "orig3":
            assert x.a < Q(7, 8) and x.b >= 6 and x.c == Q(7, 8) - x.a
        if x.d >= 4:
            assert x.c == (x.d - 2) * (1 - x.a) / 2
        for i, lam in enumerate(x.lam):
            inputs.append([key, x.d, x.N, x.a, x.b, x.c, x.A, x.B, x.C, x.stake,
                           x.gap, names[i], lam, x.p[i], x.weight[i], *x.gains[2*i:2*i+2]])
        for row in table["grid"]:
            bounds.append([key, row["N"], row["Markov"][1], row["endpoint"][1],
                           row["fractional"][1]])
    return {"designs.csv": csv_text(inputs), "bounds.csv": csv_text(bounds)}


def simulations():
    # Check archived simulation metadata and tabulate estimates, without
    # generating any paths. The interval here concerns MC sampling only.
    rows = [["design", "N", "paths", "tilt", "miss", "se", "miss_per_10000", "se_per_10000"]]
    default = [("orig3", 60, .32), ("orig8", 60, .32), ("orig3", 100, .61),
               ("orig8", 100, .59), ("new3", 100, .58), ("new8", 100, .56),
               ("audit3", 100, .50)]
    longer = [("new3", 100, .61), ("new8", 100, .61)]
    for file, expected, count in [("passage_results.txt", default, 12000),
                                  ("longer_results.txt", longer, 8000)]:
        records = [json.loads(s) for s in (REF/file).read_text().splitlines()
                   if s.startswith("{")]
        for r, (key, pct, tilt) in zip(records, expected, strict=True):
            x = design(key)
            n = x.N * pct // 100
            seed = [802013, pct, x.d, ["orig", "new", "audit"].index(key[:-1])]
            if expected is longer:
                n = 14500000 if x.d == 3 else 21500000
                seed.append(n)
            assert (r["key"], r["N"], r["paths"], r["tilt"]) == (key, n, count, tilt)
            assert r["seed"] == seed and 0 < r["shifted_misses"] < count
            p, se = r["miss"], r["se"]
            assert 0 < se < p < 1
            assert all(math.isclose(p+s*1.96*se, y)
                       for s, y in zip([-1, 1], r["approx_95pct"], strict=True))
            rows.append([key, n, count, tilt, p, se, p*10000, se*10000])
    return csv_text(rows)


def compare_ranges(text, independent):
    # Compare rounded displays from the two unrelated implementations.
    # Internal inequalities in both scripts use directed enclosures.
    for r, s in zip(csv.DictReader(io.StringIO(text)), independent["rates"]["rows"], strict=True):
        assert Q(r["m"])*10**6 == s["ppm"]
        for col, key, base, sign in [("T_score", "score_excess", ".78514", 1),
                                    ("witness_p", "pair_success_slack", ".78594", 1),
                                    ("witness_L", "pair_loss_slack", ".004", -1),
                                    ("upper_p", "pair_exclusion_slack", ".78594", -1)]:
            if not r[col]:
                assert s["ppm"] == 660 and key not in s
                continue
            margin = sign*(Q(r[col])-Q(base))
            assert margin > 0 and abs(margin-Q(s[key][0])) < Q("1e-14")


def recompute(folder):
    original = execute("checks.py", folder)
    cross = execute("comparison.py", folder)
    independent = execute("referee.py", folder)
    execute("verify_new.py", folder)
    rates = (folder/"new_ranges.csv").read_text()
    powers = (folder/"power_bounds.json").read_text()
    scalar = json.loads(independent)
    compare_ranges(rates, scalar)
    for table in json.loads(powers):
        key = dict(original="orig", revised="new", audit="audit")[table["label"]] + str(table["d"])
        x = design(key)
        assert table["factors"] == list(map(float, x.gains))
        assert table["gap"] == float(x.gap)
        for row, alt in zip(table["rows"], scalar["evidence"][key]["grid"], strict=True):
            assert row["N"] == alt["N"]
            assert float(alt["Markov"][1]) < row["original_inequality"]
            if key != "audit3":
                assert float(alt["endpoint"][1]) < row["endpoints"]
                assert float(alt["fractional"][1]) < row["general"]
    return {"results.json": original, "comparison.json": cross, "independent.json": independent,
            "power_bounds.json": powers, "new_ranges.csv": rates, **designs(scalar["evidence"]),
            "passage.csv": simulations()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--numerical", action="store_true", help="also run NumPy stress tests")
    parser.add_argument("--export", type=Path, help="save regenerated outputs in a new directory")
    args = parser.parse_args()
    with TemporaryDirectory(dir=HERE) as temp:
        computed = recompute(Path(temp))
    if args.export:
        args.export.mkdir()
        for name, data in computed.items():
            (args.export/name).write_text(data, encoding="utf-8")
    for name, data in computed.items():
        reference = (REF/name).read_text(encoding="utf-8")
        if name.endswith(".json"):
            assert json.loads(data) == json.loads(reference), name
        else:
            assert data == reference, name
        print("PASS", name)
    print("Compared archived simulation records only. No paths generated.")
    if args.numerical:
        for name in ("matrix_checks.py", "matrix_new.py", "challenges.py"):
            print(execute(name, HERE), end="")


if __name__ == "__main__":
    main()
