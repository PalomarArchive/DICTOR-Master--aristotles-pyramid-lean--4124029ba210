#!/usr/bin/env python3
"""Write Challenge.lean and Solution.lean from the Lean library (DictoHeptahedra/, DehnCanon/, DictoNesting/, Grp51/,
Rec078/, Packets/, FacePyr/).

Every definition and every theorem statement is copied character for character from the library file named in the
comment before its group. The library namespaces DictoHeptahedraProof, DehnCanon.Library, DictoNesting,
DictoNesting.Aristotle44 and Grp51.R052 become AristotlesPyramid (DictoNesting.VolA44Cleo and so on become
AristotlesPyramid.VolA44Cleo, DictoNesting.Mix057 becomes AristotlesPyramid.Mix057), and Rec078 becomes
AristotlesPyramid.FacePyramids; the definitions and theorems of Packets/ and FacePyr/ (namespaces Packets,
PacketsGen, FacePyr) go into AristotlesPyramid with the qualifier `DehnCanon.Library.` dropped; the one line `open DictoNesting.VolA44Antonius in` before `antonius_antiprism` becomes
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
    pat = re.compile(r"^(noncomputable )?(def|abbrev|theorem|lemma|structure) " + re.escape(name) + r"[ :{(]")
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
            return [ln.replace("DehnCanon.Library.", "") for ln in lines[start:end]]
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
LOCAL, LEM2, PIECES_F, WEIGHTS, ANGLES, MAIN = ("DehnCanon/Dehn2Local.lean", "Packets/Lemma2.lean", "Packets/Pieces.lean",
                                            "FacePyr/Weights.lean", "FacePyr/Angles.lean", "FacePyr/Main.lean")
FILL = "FacePyr/Fill.lean"
RSPLIT = "FacePyr/RhomboSplit.lean"
RSPLIT_DEFS = ["icoV1", "icoV2", "icoV3", "rhomboDiag", "cutN", "rhomboAt0", "cleoAt0", "antoniusMid", "cleoFar"]
RSPLIT_THMS = ["rhombo_coords", "rhombo_split"]
EDGES, GTILE, ACAPS, EDGESF, GENANT = ("FacePyr/Edges.lean", "FacePyr/GoldenTiling.lean", "FacePyr/AdmiralCaps.lean",
                                      "DehnCanon/Dehn5Edges.lean", "FacePyr/GenAnt.lean")
CV = ("have cv : ∀ {m e : ℕ} {κ : Type} {N : Fin m → R3} {B : Fin m → ℝ} {p : κ → R3} {fi fj : Fin e → Fin m}\n"
      "      {vk vl : Fin e → κ}, DehnCanon.Library.IsEdgeData N B p fi fj vk vl → IsEdgeData N B p fi fj vk vl :=\n"
      "    fun h => ⟨h.bounded, h.corner_mem, h.corner_three, h.faces_ne, h.faces_inj, h.tight, h.other, h.cover⟩\n"
      "  have ce : ∀ {m e : ℕ} {N : Fin m → R3} {B : Fin m → ℝ} {fi fj : Fin e → Fin m} {θ : Fin e → ℝ},\n"
      "      FacePyr.EdgeAngles N B fi fj θ → EdgeAngles N B fi fj θ :=\n"
      "    fun ⟨⟨κ, p, vk, vl, h⟩, h2⟩ => ⟨⟨κ, p, vk, vl, cv h⟩, h2⟩\n")
GEN = {"C": "FacePyr/GenPyrC.lean", "T": "FacePyr/GenPyrT.lean", "O": "FacePyr/GenPyrO.lean",
       "D": "Packets/GenPyrD.lean", "I": "Packets/GenPyrI.lean"}
TILE = "⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩"
NEW_THMS = [("angles_independent", ANGLES, "exact FacePyr.angles_independent"),
            ("angles_round_an_edge", MAIN, f"exact FacePyr.angles_round_an_edge {TILE} hx h1"),
            ("pyrC_angles", MAIN, "exact FacePyr.pyrC_angles θ"),
            ("pyrT_angles", MAIN, "exact FacePyr.pyrT_angles θ"),
            ("pyrO_angles", MAIN, "exact FacePyr.pyrO_angles θ"),
            ("pyrD_angles", MAIN, "exact FacePyr.pyrD_angles θ"),
            ("pyrI_angles", MAIN, "exact FacePyr.pyrI_angles θ"),
            ("antonius_angles", MAIN, "exact FacePyr.antonius_angles θ"),
            ("main_theorem_a", MAIN, f"exact FacePyr.main_theorem_a {TILE} hk i"),
            ("main_theorem_b", MAIN, f"exact FacePyr.main_theorem_b {TILE} hk"),
            ("main_theorem_only_if", MAIN, "obtain ⟨ι, T, h1, h2⟩ := h\n  exact FacePyr.main_theorem_only_if U hU "
             f"⟨ι, {TILE}, h1, h2⟩"),
            ("corollary1_alone", MAIN, "obtain ⟨ι, T, h1, h2⟩ := h\n  exact FacePyr.corollary1_alone k "
             f"⟨ι, {TILE}, h1, h2⟩"),
            ("corollary1_pairs", MAIN, "obtain ⟨ι, T, h1, h2⟩ := h\n  exact FacePyr.corollary1_pairs k l hkl "
             f"⟨ι, {TILE}, h1, h2⟩")]


def iff_proof(lib):
    """Solution proof of `FillsSpace … ↔ …` from the library equivalence `lib` (the two tiling structures agree field
    for field)."""
    return (f"constructor\n  · rintro ⟨ι, T, h1, h2⟩\n    exact ({lib}).1 ⟨ι, {TILE}, h1, h2⟩\n  · intro h\n"
            f"    obtain ⟨ι, T, h1, h2⟩ := ({lib}).2 h\n    exact ⟨ι, {TILE}, h1, h2⟩")


FILL_THMS = [(n, FILL, f"obtain ⟨ι, T, h1, h2⟩ := FacePyr.{n}\n  exact ⟨ι, {TILE}, h1, h2⟩")
             for n in ["fills_C", "fills_TO", "fills_CTO"]] + [
    ("main_theorem", FILL, iff_proof("FacePyr.main_theorem U hU")),
    ("corollary1_alone_iff", FILL, iff_proof("FacePyr.corollary1_alone_iff k")),
    ("corollary1_pairs_iff", FILL, iff_proof("FacePyr.corollary1_pairs_iff k l hkl"))]
VOL = {"VolA44Cleo": ("DictoNesting/Vol/A44Cleo.lean", ["sA", "sB"]),
       "VolA44Rhombo": ("DictoNesting/Vol/A44Rhombo.lean", ["sA", "sB"]),
       "VolA44Antonius": ("DictoNesting/Vol/A44Antonius.lean", ["sA", "sB", "sP"])}
PIECES = ["PCube", "PRoofxp", "PRoofxm", "PRoofyp", "PRoofym", "PRoofzp", "PRoofzm", "PDod", "POcta", "PIco", "PQ",
          "PCapT0", "PCapT1"]

A44_THMS = ["cleo_volume", "rhombo_volume", "antonius_volume", "antonius_eq", "rhombo_eq"]
R052_THMS = ["antonius_antiprism", "icosa_octet_density", "dodeca_cube_roofs", "dogstar_cube_roofs",
             "dodeca_dogstar_density"]
PYR_THMS = ["C_baseDihedral", "C_sideDihedral", "T_baseDihedral", "T_sideDihedral", "O_baseDihedral",
            "O_sideDihedral", "D_face", "D_baseDihedral", "D_sideDihedral", "I_face", "I_baseDihedral",
            "I_sideDihedral"]

HEADER = '''/-!
# Aristotle's Pyramid: which face pyramids fill space; Cleo-Icos, Antonius and golden rhombohedron 1 : 4 : 6; Tables 1, 2

**Informal statement.** Exact numbers `a + bφ` (`φ = gold`, the golden ratio) are pairs of integers (`ZP`, `ev`), exact
vectors triples of them (`ZV`, `evV`); `sol a b` is the solid `{x | ⟪a i, x⟫ ≤ b i for all i}` in ℝ³ (`R3`), and
`zcorn P` lists the real corners of exact data `P`.

For the icosahedron with corners `(0, ±1, ±φ)` and its cyclic permutations, and one face `v₁ = (0, 1, φ)`,
`v₂ = (0, −1, φ)`, `v₃ = (φ, 0, 1)`: the Cleo-Icos (`Cleo`) is the cone from the centre over that face, the golden
rhombohedron (`Rhombo`) is spanned by `v₁, v₂, v₃`, and Antonius (`Antonius`) is the rhombohedron less the Cleo-Icos at
its two sharp corners, the solid with the six corners `vᵢ` and `vᵢ + vⱼ`; each is given by its exact face planes, each
translated to its centroid and scaled (`Cleo` is `1/4`, `Rhombo` and `Antonius` `1/2` of an integer frame). `Cleo`
(Corollary 3) and the icosahedron pyramid `pyrISet` of the main theorem (item 7, another face, at edge 4) are separate
placements of the Cleo-Icos, and no Lean statement relates them; item 12 places `Cleo`, `Rhombo` and `Antonius` in one
frame.

1. `cleo_volume`, `rhombo_volume`, `antonius_volume`: the volumes are `(3 + √5)/6`, `3 + √5` and `2(3 + √5)/3`
   (auxiliary, for the icosahedron of edge 2; not stated in the paper; the ratios 4 and 6 of Corollary 3 follow).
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
6. Lemma 2, `angles_independent`: `π`, `arccos(1/3)`, `arccos(−1/√5)`, `arccos(−√5/3)` are linearly independent over ℚ.
7. Dihedral angles read from the set (as in DICTO's Dehn Canon): a convex polytope is a bounded intersection of finitely
   many closed half-spaces (`IsPoly`); at `x` the directions staying in `P` form a cone (`tcone`); where the directions
   `v` with `v`, `−v` both in it span a line (`linSpace`), the angle is 2π times the share of the unit disc of the
   orthogonal plane in the cone (`wedgeAngle`); `EdgeAngle P θ` says `θ` occurs so. The five face pyramids are the
   solution sets `pyrCSet`, `pyrTSet`, `pyrOSet`, `pyrDSet`, `pyrISet` (apex at the centre, one face as base; exact in
   ℚ(√5)). `pyrC_angles` … `pyrI_angles` (Table 1): the dihedral angles of each pyramid are exactly its two values;
   `antonius_angles` (Corollary 3): those of Antonius are `π − arccos(−√5/3)/2` and `3π/5` (108°).
8. Lemma 1, `angles_round_an_edge`: in a tiling of ℝ³ by convex polytopes (`ConvexTiling`: interior points, covering,
   disjoint interiors, locally finite; not necessarily face to face), round a point of an edge of a tile the angles
   of finitely many tiles add up to `2π`, each a dihedral angle of its tile, `π` or `2π`.
9. Main theorem. A tile is a similar copy (`SimilarCopy`: a positive scaling followed by a rigid motion, reflections
   allowed) of one of `facePyr k` (0 cube, 1 tetrahedron, 2 octahedron, 3 dodecahedron, 4 icosahedron);
   `FillsSpace U`: some tiling has every tile a copy of a pyramid of `U` and uses every pyramid of `U`.
   `main_theorem_a`, `main_theorem_b`: in every tiling by copies of face pyramids (and convex pieces whose dihedral
   angles are rational multiples of π, `RationalAngles`), no tile is a D or an I, and T tiles occur if and only if O
   tiles occur; `main_theorem_only_if`: a non-empty `U` that fills space is `{C}`, `{T, O}` or `{C, T, O}`.
10. Corollary 1 (the "only" halves): `corollary1_alone`, a face pyramid that fills space alone is the cube's;
   `corollary1_pairs`, two different face pyramids that fill space together are the tetrahedron's and the octahedron's.
11. The "if" half. `FillsSpaceAt U c`: some tiling has every tile a congruent copy (the image under a rigid motion,
   reflections allowed) of `c k • facePyr k` for some `k ∈ U`, one size for each kind, and uses every pyramid of `U`.
   `fills_C`, `fills_TO`, `fills_CTO`: `{C}`, `{T, O}` and `{C, T, O}` fill space so, with the cube pyramid at size
   1/2 (a cube of edge 1) and the tetrahedron and octahedron pyramids at sizes 1/2 and 1 (edge √2): six cube pyramids
   make a cube; the octet of tetrahedra and octahedra cut from their centres; the octet below the plane `z = 0` and
   unit cubes cut into cube pyramids above it. **Main theorem** `main_theorem`: a non-empty `U` fills space if and
   only if `U` is `{C}`, `{T, O}` or `{C, T, O}`. **Corollary 1** `corollary1_alone_iff`, `corollary1_pairs_iff`: a
   face pyramid fills space alone if and only if it is the cube's; two different ones fill space together if and only
   if they are the tetrahedron's and the octahedron's.
12. Corollary 3 in one frame. `icoV1`, `icoV2`, `icoV3` are `v₁, v₂, v₃`; `rhomboAt0`, `cleoAt0`, `antoniusMid` and
   `cleoFar` are `Rhombo`, `Cleo`, `Antonius` and the point reflection `-Cleo` translated along `v₁ + v₂ + v₃`
   (`rhomboDiag`), the rhombohedron's sharp corner at the centre `0`. `rhombo_coords`: `⟪cutN, a v₁ + b v₂ + c v₃⟫ =
   a + b + c`, and `rhomboAt0` is the set of the points `a v₁ + b v₂ + c v₃` with `0 ≤ a, b, c ≤ 1`. `rhombo_split`:
   **the planes `x + y + z = 1` and `2` (coordinates along `v₁, v₂, v₃`) cut the golden rhombohedron into a Cleo-Icos
   at each sharp corner and Antonius in the middle**: `cleoAt0`, `antoniusMid`, `cleoFar` are its parts with
   `x + y + z ≤ 1`, `1 ≤ x + y + z ≤ 2` and `2 ≤ x + y + z`, their union is the rhombohedron and their interiors are
   pairwise disjoint. `FacePyramids.I_goldenAngle`: the lines from the centre to the corners `iP`, `iQ`, `iQ'` of a
   face (`2v₁, 2v₂, 2v₃`) meet pairwise at `arccos(1/√5)`, the angle of the golden rhombus.

13. `cleo_antonius_fill` (Corollary 3): **the Cleo-Icos and Antonius fill space, two to one**: a tiling whose tiles,
   three for each `n ∈ ℤ³`, are translates of `Cleo`, `Antonius` and `-Cleo` (golden rhombohedra of a lattice, cut).
14. Edges. `IsEdgeData N B p fi fj vk vl` (from DICTO's Dehn Canon): `sol N B` is bounded with corners `p`, and its
   edges are exactly the `k` (faces `fi k`, `fj k`, corners `p (vk k)`, `p (vl k)`). `EdgeAngles N B fi fj θ`: such
   data exist and the dihedral angle `π − ∠(N (fi k), N (fj k))` along edge `k` is `θ k`. `table1_edges` (Table 1):
   each pyramid's base edges (on face 0) carry half the solid's dihedral angle, its side edges `360°/q`, with 4, 3, 3,
   5, 3 of each. `antonius_edges` (Corollary 3): `Antonius = (1/4) • sol antN antB`; `π − arccos(−√5/3)/2` along
   the 6 edges of the parallel faces 0 and 6 (the triangles), `3π/5` along the other 6 (zigzag); 3 edges per face.
15. Table 2 in one frame: `icosa_golden_section`: each corner `v` of the icosahedron `PIco` (edge 2) lies on an edge
   `AB` of the octahedron `POcta` with `φ² v = φ A + B` (the golden section). `admiral_caps`: **an icosahedron and
   six Admiral Caps make the regular octahedron**: `octaL` is the union of `icosa` and the six images
   `capIso k '' cap` of the Admiral Cap `cap` (two tetrahedra `PCapT0`, `PCapT1`), interiors pairwise disjoint, and
   its volume is the icosahedron's and six caps'.

Not stated here: Corollary 2 (equal numbers); the counting-map remark of Corollary 3; that the solids of Table 2 tile
space (the icosahedral octet, dodecahedra with Dogstars).

**Sources.** DICTO, *Aristotle's Pyramid* (paper #44, Part I of *The Centre Pyramids: from Plato to Kepler*), Zenodo,
version 4, doi:10.5281/zenodo.23930107 (concept doi:10.5281/zenodo.23529497): main theorem, Lemmas 1 and 2,
Table 1, Corollaries 1 and 3, Table 2. The claim examined is Aristotle's
(*On the Heavens* III.8, 306b): among solids only "the pyramid and the cube" fill space. The names Cleo-Icos, Antonius
and Admiral Caps are DICTO's; Antonius, the Admiral Caps and the icosahedral octet are DICTO's; the Cleo-Icos solid is
classical (credited in #20); the Dogstar is Hart's solid (1996, stellation 8); the icosahedron in the
octahedron at the golden section is classical (Pacioli). Euclid's roof is Euclid's
(*Elements* XIII.17); the dodecahedron–Dogstar tiling is G. W. Hart's (1996). Every definition and statement is copied
character for character from the Lean library by `scripts/mk_challenge.py` (namespaces renamed, the qualifier
`DehnCanon.Library.` dropped); the comment before each group names its file. The tiling, angle and similar-copy
definitions and Lemma 1 come from DICTO's Dehn Canon and Dehn packets entries (PALOMAR-2026-11-20-000003,
PALOMAR-2026-11-26-000007); the counting map and the tiling by unit cubes follow DICTO's entry PALOMAR-2026-11-26-000029;
the octet is Maurolico's (1529); the rational
independence of the angles is proved with Niven's theorem (Mathlib `niven`). The Lean code was written with Claude (Anthropic).
-/'''


def thm(out, fname, name, libname, solution, prefix=None, proof=None):
    if prefix:
        out.append(prefix)
    out.append(statement(fname, name) + " := by")
    out.append(("  " + (proof if proof else f"exact {libname}")) if solution else "  sorry")
    out.append("")


def build(solution):
    out = ["module", "", "public import Mathlib"]
    if solution:
        out += ["public import DictoNesting.Aristotle44", "public import Grp51.R052", "public import Rec078.Pyramids",
                "public import FacePyr.Main", "public import FacePyr.Fill", "public import FacePyr.RhomboSplit",
                "public import FacePyr.GoldenTiling", "public import FacePyr.Edges", "public import FacePyr.AdmiralCaps"]
    out += ["", "@[expose] public section", "", HEADER, "", "namespace AristotlesPyramid", ""]
    out += ["-- from ZPhi.lean", ""]
    for n in ["ZP", "ZV", "zpAdd", "zpMul", "zvAdd", "zvSmul", "zvDot", "gold", "ev", "evV"]:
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
        for n in ["sA", "sB", "tr"] + (["sP"] if p in ("POcta", "PIco") else []):
            out += block(MIX, n, p)
        out += block(MIX, "S", p) + [f"end {p}", ""]
    for n in ["cubeφ", "roof", "roofs", "dogstar", "dodeca", "icosa", "octaL", "pieceQ'", "cap"]:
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
    out.append("-- from RhomboSplit.lean")
    thm(out, RSPLIT, "I_goldenAngle", "Rec078.I_goldenAngle", solution)
    out += ["end AristotlesPyramid.FacePyramids", ""]
    out += ["namespace AristotlesPyramid", "", "open Set MeasureTheory Module", "open scoped RealInnerProductSpace Real Pointwise",
            ""]
    out += ["-- from Dehn2Poly.lean", "section", "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]", ""]
    out += block(POLY, "IsPoly") + ["", "end", ""]
    out += ["-- from Dehn2Local.lean", "section",
            "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]",
            "  [MeasurableSpace E] [BorelSpace E]", ""]
    for n in ["tcone", "linSpace", "wedgeSet", "wedgeAngle"]:
        out += block(LOCAL, n) + [""]
    out += ["end", ""]
    out += ["-- from Lemma2.lean", ""] + block(LEM2, "ConvexTiling") + [""]
    out += ["section", "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]",
            "  [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = 3)]", ""]
    out += block(LEM2, "EdgeAngle") + ["", "end", ""]
    out += ["-- from Pieces.lean", "section",
            "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]",
            "  [MeasurableSpace E] [BorelSpace E]", ""]
    out += block(PIECES_F, "SimilarCopy") + ["", "end", ""]
    out += ["-- from Weights.lean", ""] + block(WEIGHTS, "RationalAngles") + [""]
    for k, fname in GEN.items():
        out += [f"-- from {fname.split('/')[-1]}"]
        for n in [f"pyr{k}N", f"pyr{k}B", f"pyr{k}Set"]:
            out += block(fname, n)
        out.append("")
    out += ["-- from Main.lean", ""]
    for n in ["facePyr", "FillsSpace"]:
        out += block(MAIN, n) + [""]
    for n, fname, proof in NEW_THMS:
        out.append(f"-- from {fname.split('/')[-1]}")
        thm(out, fname, n, None, solution, proof=proof)
    out += ["-- from Fill.lean", ""] + block(FILL, "FillsSpaceAt") + [""]
    for n, fname, proof in FILL_THMS:
        out.append(f"-- from {fname.split('/')[-1]}")
        thm(out, fname, n, None, solution, proof=proof)
    out += ["-- from RhomboSplit.lean", ""]
    for n in RSPLIT_DEFS:
        out += block(RSPLIT, n)
    out.append("")
    for n in RSPLIT_THMS:
        thm(out, RSPLIT, n, None, solution, proof=f"exact FacePyr.{n}")
    out += ["-- from GoldenTiling.lean"]
    thm(out, GTILE, "cleo_antonius_fill", None, solution,
        proof=f"obtain ⟨T, hT⟩ := FacePyr.cleo_antonius_fill\n  exact ⟨{TILE}, hT⟩")
    out += ["-- from Dehn5Edges.lean", "section", "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]", ""]
    out += block(EDGESF, "IsEdgeData") + ["", "end", ""]
    for k, fname in GEN.items():
        out += [f"-- from {fname.split('/')[-1]}"]
        for n in [f"pyr{k}Fi", f"pyr{k}Fj"]:
            out += block(fname, n)
    out += ["-- from GenAnt.lean"]
    for n in ["antN", "antB", "antFi", "antFj"]:
        out += block(GENANT, n)
    out += ["", "-- from Edges.lean", ""] + block(EDGES, "EdgeAngles") + [""]
    thm(out, EDGES, "table1_edges", None, solution,
        proof=CV + "  obtain ⟨a, b, c, d, e, f⟩ := FacePyr.table1_edges\n  exact ⟨ce a, ce b, ce c, ce d, ce e, f⟩")
    thm(out, EDGES, "antonius_edges", None, solution,
        proof=CV + "  obtain ⟨a, b, c⟩ := FacePyr.antonius_edges\n  exact ⟨a, ce b, c⟩")
    out += ["-- from Fill.lean"]
    for n in ["flipL", "permL"]:
        out += block(FILL, n)
    out += ["", "-- from AdmiralCaps.lean"]
    for n in ["cycL", "capIso"]:
        out += block(ACAPS, n)
    out.append("")
    for n in ["icosa_golden_section", "admiral_caps"]:
        thm(out, ACAPS, n, None, solution, prefix="open Mix057 in", proof=f"exact FacePyr.{n}")
    out += ["end AristotlesPyramid", ""]
    return "\n".join(out)


(ROOT / "Challenge.lean").write_text(build(False), encoding="utf-8")
(ROOT / "Solution.lean").write_text(build(True), encoding="utf-8")
print("wrote Challenge.lean and Solution.lean")
