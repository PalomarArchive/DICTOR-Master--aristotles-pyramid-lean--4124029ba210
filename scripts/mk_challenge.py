#!/usr/bin/env python3
"""Write Challenge.lean and Solution.lean from the Lean library (DictoHeptahedra/, DehnCanon/, DictoNesting/, Grp51/,
Rec078/).

Every definition and every theorem statement is copied character for character from the library file named in the
comment before its group. The library namespaces DictoHeptahedraProof, DehnCanon.Library, DictoNesting,
DictoNesting.Aristotle44 and Grp51.R052 become AristotlesPyramid (DictoNesting.VolA44Cleo and so on become
AristotlesPyramid.VolA44Cleo, DictoNesting.Mix057 becomes AristotlesPyramid.Mix057), and Rec078 becomes
AristotlesPyramid.FacePyramids; the one line `open DictoNesting.VolA44Antonius in` before `antonius_antiprism` becomes
`open AristotlesPyramid.VolA44Antonius in`. Challenge.lean proves nothing (each proof is `sorry`); Solution.lean is the
same text with each proof taken from the library.
Run from the repository root: python3 scripts/mk_challenge.py
"""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

STOPS = ("/--", "/-!", "lemma ", "theorem ", "def ", "noncomputable ", "abbrev ", "instance ", "set_option ",
         "end ", "namespace ", "open ", "section", "@[", "variable ")


def block(fname, name, ns=None):
    """The docstring and text of the declaration `name` in fname (inside `namespace ns … end ns` if ns is given): up to
    the next blank line or declaration."""
    lines = (ROOT / fname).read_text(encoding="utf-8").split("\n")
    lo, hi = 0, len(lines)
    if ns is not None:
        lo = lines.index(f"namespace {ns}")
        hi = lines.index(f"end {ns}", lo)
    pat = re.compile(r"^(noncomputable )?(def|abbrev|theorem|lemma) " + re.escape(name) + r"[ :{(]")
    for i in range(lo, hi):
        if pat.match(lines[i]):
            start = i
            if lines[i - 1].rstrip().endswith("-/"):
                j = i - 1
                while not lines[j].startswith("/-"):
                    j -= 1
                if lines[j].startswith("/--"):
                    start = j
            end = i + 1
            while end < hi and lines[end].strip() != "" and not lines[end].startswith(STOPS):
                end += 1
            return lines[start:end]
    raise SystemExit(f"{name} not found in {fname}")


def statement(fname, name):
    """Docstring and statement of theorem `name` (up to `:=`), without its proof."""
    text = "\n".join(block(fname, name))
    head, sep, _ = text.partition(" :=")
    if not sep:
        raise SystemExit(f"no := in {name}")
    return head


ZPHI, R3F, POLY, BRIDGE, GROWTH = ("DictoHeptahedra/ZPhi.lean", "DehnCanon/Dehn2R3.lean", "DehnCanon/Dehn2Poly.lean",
                                   "DictoNesting/DehnBridge.lean", "DictoNesting/Growth.lean")
A44, MIX, R052, PYR = ("DictoNesting/Aristotle44.lean", "DictoNesting/Vol/Mix057.lean", "Grp51/R052.lean",
                       "Rec078/Pyramids.lean")
VOL = {"VolA44Cleo": ("DictoNesting/Vol/A44Cleo.lean", ["sA", "sB"]),
       "VolA44Rhombo": ("DictoNesting/Vol/A44Rhombo.lean", ["sA", "sB"]),
       "VolA44Antonius": ("DictoNesting/Vol/A44Antonius.lean", ["sA", "sB", "sP"])}
PIECES = ["PCube", "PRoofxp", "PRoofxm", "PRoofyp", "PRoofym", "PRoofzp", "PRoofzm", "PDod", "POcta", "PIco", "PQ"]

A44_THMS = ["cleo_volume", "rhombo_volume", "antonius_volume", "antonius_eq", "rhombo_eq"]
R052_THMS = ["antonius_antiprism", "icosa_octet_density", "dodeca_cube_roofs", "dogstar_cube_roofs",
             "dodeca_dogstar_density"]
PYR_THMS = ["C_baseDihedral", "C_sideDihedral", "T_baseDihedral", "T_sideDihedral", "O_baseDihedral",
            "O_sideDihedral", "D_face", "D_baseDihedral", "D_sideDihedral", "I_face", "I_baseDihedral",
            "I_sideDihedral"]

HEADER = '''/-!
# Aristotle's Pyramid: Cleo-Icos, Antonius and golden rhombohedron 1 : 4 : 6, Antonius an antiprism, Tables 1 and 2

**Informal statement.** Exact numbers `a + bφ` (`φ = gold`, the golden ratio) are pairs of integers (`ZP`, `ev`), exact
vectors triples of them (`ZV`, `evV`); `sol a b` is the solid `{x | ⟪a i, x⟫ ≤ b i for all i}` in ℝ³ (`R3`), and
`zcorn P` lists the real corners of exact data `P`.

For the icosahedron with corners `(0, ±1, ±φ)` and its cyclic permutations, and one face `v₁ = (0, 1, φ)`,
`v₂ = (0, −1, φ)`, `v₃ = (φ, 0, 1)`: the Cleo-Icos (`Cleo`) is the cone from the centre over that face, the golden
rhombohedron (`Rhombo`) is spanned by `v₁, v₂, v₃`, and Antonius (`Antonius`) is the rhombohedron less the Cleo-Icos at
its two sharp corners, the solid with the six corners `vᵢ` and `vᵢ + vⱼ`; each is given by its exact face planes.

1. `cleo_volume`, `rhombo_volume`, `antonius_volume`: the volumes are `(3 + √5)/6`, `3 + √5` and `2(3 + √5)/3`.
2. `antonius_eq`, `rhombo_eq`: **Antonius has exactly 4 times the volume of the Cleo-Icos, the golden rhombohedron
   exactly 6 times** (Corollary 3).
3. `antonius_antiprism`: **Antonius is a trigonal antiprism** (Corollary 3): its solid is the convex hull of its six
   listed corners, which are exactly its extreme points; each of its 8 face planes passes through exactly 3 corners
   and each corner lies on exactly 4 faces; faces 0 and 6 (corners 0, 1, 2 and 3, 4, 5) lie in parallel planes on
   either side of the centre; the point reflection in the centre permutes the corners; and `R2 / 2` is orthogonal
   (`R2 R2ᵀ = 4 I`), permutes the corners, keeps each of the two triangles and moves every corner (a three-fold axis).
4. `FacePyramids.*_baseDihedral`, `FacePyramids.*_sideDihedral` (Table 1): with the apex at the centre `0` and one
   exact base face, the dihedral angles of the face pyramids of the cube, tetrahedron, octahedron, dodecahedron and
   icosahedron (the Cleo-Icos) along a base edge are `π/4`, `arccos(1/3)/2`, `(π − arccos(1/3))/2`,
   `arccos(−1/√5)/2`, `arccos(−√5/3)/2`, and along a side edge `2π/3`, `2π/3`, `π/2`, `2π/3`, `2π/5`; `dihedral P Q R S`
   is the angle along the line `PQ` between the half-planes through `R` and `S`. `D_face`, `I_face`: the base corners
   used are equidistant from the centre with equal sides.
5. Table 2 (volume ratios): `icosa_octet_density`: in DICTO's icosahedral octet the icosahedra (one of edge 1 per
   octahedron of edge `φ²/√2`, one of edge 1/2 per tetrahedron of that edge, the tetrahedron counted as four face
   pyramids `Q′`) take `(175 − 75√5)/12` of the octet cell; `dodeca_cube_roofs`, `dogstar_cube_roofs`: the
   dodecahedron of edge 1 has the volume of the cube of edge `φ` and six of Euclid's roofs, the Dogstar the cube less
   six roofs; `dodeca_dogstar_density`: one dodecahedron per two cubes takes `(5 + √5)/8`.

Not stated here: the paper's main theorem (which sets of face pyramids fill space), its Lemmas 1 and 2 and
Corollaries 1 and 2; that the Cleo-Icos and Antonius, or the solids of Table 2, tile space; Antonius's own dihedral
angles.

**Sources.** DICTO, *Aristotle's Pyramid* (paper #44, Part I of *The Centre Pyramids: from Plato to Kepler*), Zenodo,
version 4, doi:10.5281/zenodo.23930107 (concept doi:10.5281/zenodo.23529497): Table 1, Corollary 3, Table 2. The claim examined is Aristotle's
(*On the Heavens* III.8, 306b): among solids only "the pyramid and the cube" fill space. The Cleo-Icos, Antonius,
the Admiral Caps, the Dogstar and the icosahedral octet are DICTO's, with their names; Euclid's roof is Euclid's
(*Elements* XIII.17); the dodecahedron–Dogstar tiling is G. W. Hart's (1996). Every definition and statement is copied
character for character from the Lean library by `scripts/mk_challenge.py` (namespaces renamed); the comment before
each group names its file. The Lean code was written with Claude (Anthropic).
-/'''


def thm(out, fname, name, libname, solution, prefix=None):
    if prefix:
        out.append(prefix)
    out.append(statement(fname, name) + " := by")
    out.append(f"  exact {libname}" if solution else "  sorry")
    out.append("")


def build(solution):
    out = ["module", "", "public import Mathlib"]
    if solution:
        out += ["public import DictoNesting.Aristotle44", "public import Grp51.R052", "public import Rec078.Pyramids"]
    out += ["", "@[expose] public section", "", HEADER, "", "namespace AristotlesPyramid", ""]
    out += ["-- from ZPhi.lean", ""]
    for n in ["ZP", "ZV", "zpAdd", "zpMul", "zvSmul", "zvDot", "gold", "ev", "evV"]:
        out += block(ZPHI, n) + [""]
    out += ["-- from Dehn2R3.lean", ""] + block(R3F, "R3") + [""]
    out += ["-- from Dehn2Poly.lean", "section", "open scoped RealInnerProductSpace", "",
            "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]", ""]
    out += block(POLY, "sol") + ["", "end", ""]
    out += ["-- from DehnBridge.lean", "section", ""] + block(BRIDGE, "toR3") + ["", "variable {m : ℕ}", ""]
    for n in ["nR", "bR"]:
        out += block(BRIDGE, n)
    out += ["", "end", ""]
    out += ["-- from Growth.lean", ""] + block(GROWTH, "zcorn") + ["", "end AristotlesPyramid", ""]
    for ns, (fname, names) in VOL.items():
        out += [f"-- from {fname.split('/')[-1]}", f"namespace AristotlesPyramid.{ns}", ""]
        for n in names:
            out += block(fname, n)
        out += ["", f"end AristotlesPyramid.{ns}", ""]
    out += ["-- from Aristotle44.lean", "namespace AristotlesPyramid", "", "open MeasureTheory", "open scoped Pointwise",
            ""]
    for n in ["Cleo", "Rhombo", "Antonius"]:
        out += block(A44, n)
    out.append("")
    for n in A44_THMS:
        thm(out, A44, n, f"DictoNesting.Aristotle44.{n}", solution)
    out += ["end AristotlesPyramid", ""]
    out += ["-- from Mix057.lean", "namespace AristotlesPyramid.Mix057", "", "open MeasureTheory Set",
            "open scoped RealInnerProductSpace Pointwise", ""]
    out += block(MIX, "piece") + [""]
    for p in PIECES:
        out += [f"namespace {p}"]
        for n in ["sA", "sB", "tr"]:
            out += block(MIX, n, p)
        out += block(MIX, "S", p) + [f"end {p}", ""]
    for n in ["cubeφ", "roof", "roofs", "dogstar", "dodeca", "icosa", "octaL", "pieceQ'"]:
        out += block(MIX, n)
    out += ["", "end AristotlesPyramid.Mix057", ""]
    out += ["-- from R052.lean", "namespace AristotlesPyramid", "", "open Set MeasureTheory", "open scoped Pointwise",
            ""]
    for n in ["antNeg", "antRot", "R2", "R2app"]:
        out += block(R052, n)
    out.append("")
    for n in R052_THMS:
        thm(out, R052, n, f"Grp51.R052.{n}", solution,
            "open AristotlesPyramid.VolA44Antonius in" if n == "antonius_antiprism" else None)
    out += ["end AristotlesPyramid", ""]
    out += ["-- from Pyramids.lean", "namespace AristotlesPyramid.FacePyramids", "", "open Real", ""]
    for n in ["V3", "dot", "perp", "ang", "dihedral", "d2"]:
        out += block(PYR, n) + [""]
    for n in ["cP", "cQ", "cQ'", "tP", "tQ", "tQ'", "oP", "oQ", "oQ'", "dP", "dQ", "dQ'", "dR", "iP", "iQ", "iQ'"]:
        out += block(PYR, n)
    out.append("")
    for n in PYR_THMS:
        thm(out, PYR, n, f"Rec078.{n}", solution)
    out += ["end AristotlesPyramid.FacePyramids", ""]
    return "\n".join(out)


(ROOT / "Challenge.lean").write_text(build(False), encoding="utf-8")
(ROOT / "Solution.lean").write_text(build(True), encoding="utf-8")
print("wrote Challenge.lean and Solution.lean")
