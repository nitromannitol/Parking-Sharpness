#!/usr/bin/env python3
"""Write ASSUMPTIONS.md: the results of other works that the paper quotes, with their statements and proofs.

This lists each node whose state is `FROZEN`, with where the paper cites it,
the verbatim Lean proposition, and the companion theorem that proves it.

    python3 tools/assumptions.py            # write ASSUMPTIONS.md
    python3 tools/assumptions.py --check    # fail if the file on disk is stale
"""
import pathlib, re, sys

try:
    import yaml
except ImportError:
    sys.exit("assumptions.py: PyYAML is required")

ROOT = pathlib.Path(__file__).resolve().parent.parent
BEGIN, END = "-- FROZEN-STATEMENT-BEGIN", "-- FROZEN-STATEMENT-END"


def frozen_block(path):
    t = (ROOT / path).read_text(encoding="utf-8")
    return t[t.index(BEGIN) + len(BEGIN):t.index(END)].strip("\n")


def companions(nodes):
    """Assumed propositions for which this repository also supplies a proof.

    The proof lives beside the proposition in a `*Proved.lean` companion; some
    prove it outright and some under hypotheses the paper's setting satisfies.
    """
    out = {
        "Bernstein": {"id": "Parking.External.bernstein",
                      "file": "Parking/External/BernsteinProved.lean", "unconditional": True},
        "DonskerVaradhan": {"id": "Parking.External.donskerVaradhanRange_holds",
                            "file": "Parking/External/DonskerVaradhanProved.lean",
                            "unconditional": True},
        "MultivariateBerryEsseen": {"id": "Parking.External.multivariateBerryEsseen",
                                     "file": "Parking/External/MultivariateBerryEsseenProved.lean",
                                     "unconditional": True},
        "OrientedStoppingStability": {
            "id": "Parking.External.orientedStoppingStability_holds",
            "file": "Parking/External/OrientedStoppingStabilityUnconditional.lean",
            "unconditional": True},
        "SandpileGrowth": {
            "id": "Parking.External.sandpileGrowth_holds",
            "file": "Parking/External/SandpileGrowthUnconditional.lean", "unconditional": True},
        "SpatialFixedTimeTightness": {
            "id": "Parking.External.spatialFixedTimeTightness",
            "file": "Parking/External/SpatialFixedTimeTightnessProved.lean", "unconditional": True},
        "SpatialOdometerScaling": {
            "id": "Parking.External.spatialOdometerScaling_holds",
            "file": "Parking/External/SpatialOdometerScalingUnconditional.lean",
            "unconditional": True},
        "SpatialStoppingStability": {
            "id": "Parking.External.spatialStoppingStability_holds",
            "file": "Parking/External/SpatialStoppingStabilityUnconditional.lean",
            "unconditional": True},
    }
    # A proof with no hypothesis, listed above, takes precedence over a conditional companion.
    for n in nodes:
        if n.get("state") in ("SEALED", "PROVED") and n["file"].endswith("Proved.lean"):
            out.setdefault(pathlib.Path(n["file"]).name[: -len("Proved.lean")], n)
    return out


# Inputs of the divisible sandpile formalization that appear among the remaining inputs of a
# presentation, with the theorem of the pinned formalization that proves each.
UPSTREAM_PROOFS = {
    "Sandpile.External.ContinuumStoppingStability":
        "Sandpile.External.continuumStoppingStability_holds",
    "Sandpile.External.ContinuumOptimalStopping":
        "Sandpile.External.continuumOptimalStopping_holds",
}


def bridge_proof(n):
    """A theorem outside `External/` and `Frozen/` whose type is exactly the assumed proposition.

    Such a theorem discharges the hypothesis unconditionally, wherever it lives (for example a
    `Bridge/` module proving the proposition from a library).
    """
    export = n["export"]
    short = export.split(".")[-1]
    names = {re.escape(export), r"External\." + re.escape(short)}
    pat = re.compile(r"^theorem\s+(\S+)\s*:\s*(?:" + "|".join(names) + r")\s*:=", re.M)
    pkg = pathlib.Path(n["file"]).parts[0]
    for f in sorted((ROOT / pkg).rglob("*.lean")):
        rel = f.relative_to(ROOT)
        if "External" in rel.parts or "Frozen" in rel.parts:
            continue
        m = pat.search(f.read_text(encoding="utf-8"))
        if m:
            return {"id": m.group(1), "file": str(rel)}
    return None


def conditional(c):
    """The frozen statement of a companion node, when it carries hypotheses; else None.

    A companion `theorem NAME : PROP` proves the assumed proposition outright.  One with
    binders proves it only under them (for example only on transient graphs), and the reader
    must see which, so its statement is shown beside the assumed one.
    """
    if c.get("conditional_theorem"):
        source = (ROOT / c["file"]).read_text(encoding="utf-8")
        start = re.search(r"(?m)^theorem\s+" + re.escape(c["id"]) + r"\b", source)
        if not start:
            raise ValueError(f"missing conditional theorem {c['id']}")
        return source[start.start():].split(":=", 1)[0].rstrip()
    if c.get("unconditional") or "file" not in c or not c["file"].endswith("Proved.lean"):
        return None
    block = frozen_block(c["file"])
    body = re.sub(r"(?s)^\s*/--.*?-/\s*", "", block)
    if re.fullmatch(r"(?s)theorem\s+\S+\s*:\s*\S+\s*", body):
        return None
    # Show the statement only: a frozen block may also carry the proof after `:=`.
    return block.split(":=", 1)[0].rstrip()


def render():
    man = yaml.safe_load((ROOT / "ledger" / "manifest.yaml").read_text(encoding="utf-8"))
    assumed = [n for n in man["nodes"] if n.get("state") == "FROZEN"]
    comp = companions(man["nodes"])
    out = ["# Results of other works", ""]
    if not assumed:
        out += ["Nothing.  Every registered statement in this repository is proved here,",
                "from Mathlib and the libraries named in the README; no result is carried",
                "as an assumed hypothesis.", ""]
        return "\n".join(out)
    for n in assumed:
        stem = pathlib.Path(n["file"]).stem
        if stem not in comp:
            b = bridge_proof(n)
            if b:
                comp[stem] = b
    withproof = [n for n in assumed if pathlib.Path(n["file"]).stem in comp]
    all_unconditional = len(withproof) == len(assumed) and not any(
        conditional(comp[pathlib.Path(n["file"]).stem]) for n in withproof)
    if all_unconditional:
        out += [
            "The propositions below are the results that the paper quotes from other works.",
            "Each is stated as a Lean proposition in `Parking/External/`.",
            "Each is proved in this repository, with no hypothesis, by the theorem named in its entry.",
            "Some theorem statements in `Parking/Frozen/` and `Parking/MainTheorems.lean` take",
            "these propositions as explicit hypotheses.",
            "The statements in `Parking/MainTheoremsUnconditional.lean` apply the proofs and take none.",
            "",
        ]
    else:
        out += [
            "The propositions below are the results that the paper quotes from other works.",
            "Some are proved by companion theorems, possibly under further hypotheses.",
            "Others are not proved here.",
            "A proposition need not occur as a hypothesis of any theorem statement.",
            "",
        ]
    out += [
        f"There are {len(assumed)} of them.  Each entry gives the node id, where the paper",
        "cites the result, and the verbatim Lean proposition, docstring included.",
        "",
        "This file is generated by `python3 tools/assumptions.py` from",
        "`ledger/manifest.yaml` and the Lean sources; do not edit it by hand.",
        "",
    ]
    if all_unconditional:
        out += [f"**All {len(assumed)} are proved**; each is marked below with its theorem.", ""]
    elif withproof and len(withproof) == len(assumed):
        out += [f"**All {len(assumed)} have companion proofs**; each is marked below with its "
                "theorem.", ""]
    elif withproof:
        out += [(f"Of these, **{len(withproof)} have companion proofs**; each is marked below with its theorem. "
                 if len(withproof) > 1 else
                 "Of these, **one is also proved in this repository** and so need not "
                 "be taken on trust; it is marked below with the theorem that proves it. ") +
                (f"The remaining **{len(assumed) - len(withproof)}** have no companion proof here."
                 if len(assumed) - len(withproof) != 1 else
                 "The remaining **1** has no companion proof here."), ""]
        ncond = sum(1 for n in withproof if conditional(comp[pathlib.Path(n["file"]).stem]))
        if ncond:
            out[-2] += ((f" Of the {len(withproof)} proofs, **{ncond}** hold only under hypotheses "
                         "of their own, shown with them; where those fail, the result is still assumed.")
                        if len(withproof) > 1 else
                        (" That proof holds only under hypotheses of its own, shown with it; where "
                         "those fail, the result is still assumed."))
    presentations = man.get("presentations", [])
    if presentations:
        out += ["## Alternative theorem presentations", "",
                "These results discharge some or all cited inputs. The remaining explicit",
                "literature hypotheses are listed for each declaration; ordinary model and",
                "law hypotheses are unchanged.", "",
                "| Declaration | Source node | Remaining literature inputs |",
                "| --- | --- | --- |"]
        for p in presentations:
            inputs = p.get("remaining_inputs", [])
            remaining = ", ".join(
                f"`{name}` (proved upstream by `{UPSTREAM_PROOFS[name]}`)"
                if name in UPSTREAM_PROOFS else f"`{name}`" for name in inputs) if inputs else "None"
            out.append(f"| `{p['export']}` | `{p['source_node']}` | {remaining} |")
        out.append("")
    for n in sorted(assumed, key=lambda x: x["id"]):
        c = comp.get(pathlib.Path(n["file"]).stem)
        cond = conditional(c) if c else None
        if cond:
            line = (f"* **Also proved here, under hypotheses**, by `{c['id']}` in `{c['file']}`, "
                    "whose statement is shown after the assumed one; where those hypotheses "
                    "hold, this hypothesis can be discharged, and elsewhere it is assumed")
        elif c:
            line = f"* **Proved** by `{c['id']}` in `{c['file']}`"
        else:
            line = "* **Not proved here**"
        if pathlib.Path(n["file"]).stem in ("SpatialFixedTimeTightness", "SpatialStoppingStability"):
            line += "; no registered result takes this proposition as a hypothesis"
        out += [f"## `{n['id']}`", "",
                f"* **Lean name** `{n['export']}`",
                f"* **File** `{n['file']}`",
                f"* **Cited at** {n['source']}",
                line,
                "",
                "```lean",
                frozen_block(n["file"]),
                "```",
                ""]
        if cond:
            out += [f"The proof `{c['id']}`:", "", "```lean", cond, "```", ""]
    return "\n".join(out)


text = render()
target = ROOT / "ASSUMPTIONS.md"
if "--check" in sys.argv[1:]:
    cur = target.read_text(encoding="utf-8") if target.exists() else ""
    if cur != text:
        sys.exit("assumptions: ASSUMPTIONS.md is stale; rerun tools/assumptions.py")
    print("assumptions: OK (ASSUMPTIONS.md is current)")
else:
    target.write_text(text, encoding="utf-8")
    n = text.count("\n## `")
    print(f"assumptions: wrote ASSUMPTIONS.md ({n} registered input(s))")
