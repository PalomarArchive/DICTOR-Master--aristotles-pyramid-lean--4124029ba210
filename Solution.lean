module

public import Mathlib
public import DictoNesting.Aristotle44
public import Grp51.R052
public import Rec078.Pyramids
public import FacePyr.Main
public import FacePyr.Fill
public import FacePyr.RhomboSplit
public import FacePyr.GoldenTiling
public import FacePyr.Edges
public import FacePyr.AdmiralCaps

@[expose] public section

/-!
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
-/

namespace AristotlesPyramid

-- from ZPhi.lean

/-- `a + b φ`. -/
abbrev ZP := ℤ × ℤ

/-- A vector with entries in `ℤ[φ]`. -/
abbrev ZV := ZP × ZP × ZP

def zpAdd (x y : ZP) : ZP := (x.1 + y.1, x.2 + y.2)

def zpMul (x y : ZP) : ZP := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def zvAdd (u v : ZV) : ZV := (zpAdd u.1 v.1, zpAdd u.2.1 v.2.1, zpAdd u.2.2 v.2.2)

def zvSmul (c : ZP) (u : ZV) : ZV := (zpMul c u.1, zpMul c u.2.1, zpMul c u.2.2)

def zvDot (u v : ZV) : ZP := zpAdd (zpAdd (zpMul u.1 v.1) (zpMul u.2.1 v.2.1)) (zpMul u.2.2 v.2.2)

/-- The golden ratio. -/
noncomputable def gold : ℝ := (1 + Real.sqrt 5) / 2

/-- The real number `a + b φ`. -/
noncomputable def ev (x : ZP) : ℝ := x.1 + x.2 * gold

/-- The real vector of a `ℤ[φ]` vector. -/
noncomputable def evV (u : ZV) : Fin 3 → ℝ := ![ev u.1, ev u.2.1, ev u.2.2]

-- from Dehn2R3.lean

/-- Coordinate 3-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

-- from Dehn2Poly.lean
section
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The solution set of a system of linear inequalities `⟪a i, x⟫ ≤ b i`. -/
def sol {ι : Type} (a : ι → E) (b : ι → ℝ) : Set E := {x | ∀ i, ⟪a i, x⟫ ≤ b i}

end

-- from DehnBridge.lean
section

/-- `Fin 3 → ℝ` into Euclidean space. -/
noncomputable def toR3 : (Fin 3 → ℝ) →ₗ[ℝ] R3 := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap

variable {m : ℕ}

/-- The data in Euclidean space. -/
noncomputable def nR (a : Fin m → ZV) : Fin m → R3 := fun i => toR3 (evV (a i))
noncomputable def bR (b : Fin m → ZP) : Fin m → ℝ := fun i => ev (b i)

end

-- from Growth.lean

/-- The real corners of exact data. -/
noncomputable def zcorn {n : ℕ} (P : Fin n → ZV) : Fin n → R3 := fun k => toR3 (evV (P k))

end AristotlesPyramid

-- from A44Cleo.lean
namespace AristotlesPyramid.VolA44Cleo

def sA : Fin 4 → ZV := ![((16, 0), (-16, -16), (0, -16)), ((16, 0), (16, 16), (0, -16)), ((0, -32), (0, 0), (0, 0)), ((-32, 32), (0, 0), (0, 32))]
def sB : Fin 4 → ZP := ![(32, 32), (32, 32), (32, 32), (32, 32)]

end AristotlesPyramid.VolA44Cleo

-- from A44Rhombo.lean
namespace AristotlesPyramid.VolA44Rhombo

def sA : Fin 6 → ZV := ![((4, 0), (-4, -4), (0, -4)), ((4, 0), (4, 4), (0, -4)), ((0, 8), (0, 0), (0, 0)), ((0, -8), (0, 0), (0, 0)), ((-4, 0), (-4, -4), (0, 4)), ((-4, 0), (4, 4), (0, 4))]
def sB : Fin 6 → ZP := ![(8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8)]

end AristotlesPyramid.VolA44Rhombo

-- from A44Antonius.lean
namespace AristotlesPyramid.VolA44Antonius

def sA : Fin 8 → ZV := ![((8, -8), (0, 0), (0, -8)), ((0, -8), (0, 0), (0, 0)), ((4, 0), (4, 4), (0, -4)), ((-4, 0), (4, 4), (0, 4)), ((-4, 0), (-4, -4), (0, 4)), ((4, 0), (-4, -4), (0, -4)), ((-8, 8), (0, 0), (0, 8)), ((0, 8), (0, 0), (0, 0))]
def sB : Fin 8 → ZP := ![(8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8)]
def sP : Fin 6 → ZV := ![((0, -1), (2, 0), (-1, 0)), ((0, -1), (-2, 0), (-1, 0)), ((0, 1), (0, 0), (1, -2)), ((0, -1), (0, 0), (-1, 2)), ((0, 1), (-2, 0), (1, 0)), ((0, 1), (2, 0), (1, 0))]

end AristotlesPyramid.VolA44Antonius

-- from Aristotle44.lean
namespace AristotlesPyramid

open MeasureTheory
open scoped Pointwise

noncomputable def Cleo : Set R3 := (1 / 4 : ℝ) • sol (nR VolA44Cleo.sA) (bR VolA44Cleo.sB)
noncomputable def Rhombo : Set R3 := (1 / 2 : ℝ) • sol (nR VolA44Rhombo.sA) (bR VolA44Rhombo.sB)
noncomputable def Antonius : Set R3 := (1 / 2 : ℝ) • sol (nR VolA44Antonius.sA) (bR VolA44Antonius.sB)

theorem cleo_volume : volume Cleo = ENNReal.ofReal ((3 + √5) / 6) := by
  exact DictoNesting.Aristotle44.cleo_volume

theorem rhombo_volume : volume Rhombo = ENNReal.ofReal (3 + √5) := by
  exact DictoNesting.Aristotle44.rhombo_volume

theorem antonius_volume : volume Antonius = ENNReal.ofReal (2 * (3 + √5) / 3) := by
  exact DictoNesting.Aristotle44.antonius_volume

/-- **Antonius has exactly four times the volume of the Cleo-Icos.** -/
theorem antonius_eq : volume Antonius = 4 * volume Cleo := by
  exact DictoNesting.Aristotle44.antonius_eq

/-- **The golden rhombohedron has exactly six times the volume of the Cleo-Icos.** -/
theorem rhombo_eq : volume Rhombo = 6 * volume Cleo := by
  exact DictoNesting.Aristotle44.rhombo_eq

end AristotlesPyramid

-- from Mix057.lean
namespace AristotlesPyramid.Mix057

open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise

/-- A solid round the origin translated by `t`. -/
noncomputable def piece {n : ℕ} (t : ZV) (A : Fin n → ZV) (B : Fin n → ZP) : Set R3 :=
  toR3 (evV t) +ᵥ sol (nR A) (bR B)

namespace PCube
def sA : Fin 6 → ZV := ![((1, 1), (0, 0), (0, 0)), ((0, 0), (1, 1), (0, 0)), ((0, 0), (0, 0), (1, 1)), ((0, 0), (0, 0), (-1, -1)), ((0, 0), (-1, -1), (0, 0)), ((-1, -1), (0, 0), (0, 0))]
def sB : Fin 6 → ZP := ![(1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2)]
def tr : ZV := ((0, 0), (0, 0), (0, 0))
/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB
end PCube

namespace PRoofxp
def sA : Fin 5 → ZV := ![((1, 1), (0, 0), (0, 0)), ((-1, -1), (0, 1), (0, 0)), ((-1, 0), (0, 0), (0, 1)), ((-1, 0), (0, 0), (0, -1)), ((-1, -1), (0, -1), (0, 0))]
def sB : Fin 5 → ZP := ![(0, 1), (1, 0), (2, 0), (2, 0), (1, 0)]
def tr : ZV := ((1, 0), (0, 0), (0, 0))
/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB
end PRoofxp

namespace PRoofxm
def sA : Fin 5 → ZV := ![((-1, -1), (0, 0), (0, 0)), ((1, 1), (0, 1), (0, 0)), ((1, 0), (0, 0), (0, 1)), ((1, 0), (0, 0), (0, -1)), ((1, 1), (0, -1), (0, 0))]
def sB : Fin 5 → ZP := ![(0, 1), (1, 0), (2, 0), (2, 0), (1, 0)]
def tr : ZV := ((-1, 0), (0, 0), (0, 0))
/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB
end PRoofxm

namespace PRoofyp
def sA : Fin 5 → ZV := ![((0, 0), (1, 1), (0, 0)), ((0, 1), (-1, 0), (0, 0)), ((0, 0), (-1, -1), (0, 1)), ((0, 0), (-1, -1), (0, -1)), ((0, -1), (-1, 0), (0, 0))]
def sB : Fin 5 → ZP := ![(0, 1), (2, 0), (1, 0), (1, 0), (2, 0)]
def tr : ZV := ((0, 0), (1, 0), (0, 0))
/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB
end PRoofyp

namespace PRoofym
def sA : Fin 5 → ZV := ![((0, 0), (-1, -1), (0, 0)), ((0, 1), (1, 0), (0, 0)), ((0, 0), (1, 1), (0, 1)), ((0, 0), (1, 1), (0, -1)), ((0, -1), (1, 0), (0, 0))]
def sB : Fin 5 → ZP := ![(0, 1), (2, 0), (1, 0), (1, 0), (2, 0)]
def tr : ZV := ((0, 0), (-1, 0), (0, 0))
/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB
end PRoofym

namespace PRoofzp
def sA : Fin 5 → ZV := ![((0, 0), (0, 0), (1, 1)), ((0, 1), (0, 0), (-1, -1)), ((0, 0), (0, 1), (-1, 0)), ((0, 0), (0, -1), (-1, 0)), ((0, -1), (0, 0), (-1, -1))]
def sB : Fin 5 → ZP := ![(0, 1), (1, 0), (2, 0), (2, 0), (1, 0)]
def tr : ZV := ((0, 0), (0, 0), (1, 0))
/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB
end PRoofzp

namespace PRoofzm
def sA : Fin 5 → ZV := ![((0, 0), (0, 0), (-1, -1)), ((0, 1), (0, 0), (1, 1)), ((0, 0), (0, 1), (1, 0)), ((0, 0), (0, -1), (1, 0)), ((0, -1), (0, 0), (1, 1))]
def sB : Fin 5 → ZP := ![(0, 1), (1, 0), (2, 0), (2, 0), (1, 0)]
def tr : ZV := ((0, 0), (0, 0), (-1, 0))
/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB
end PRoofzm

namespace PDod
def sA : Fin 12 → ZV := ![((0, 1), (1, 0), (0, 0)), ((0, 1), (0, 0), (1, 1)), ((0, 0), (0, 1), (1, 0)), ((0, 1), (0, 0), (-1, -1)), ((0, 0), (1, 1), (0, -1)), ((1, 1), (0, -1), (0, 0)), ((0, 0), (-1, -1), (0, 1)), ((0, 0), (-1, -1), (0, -1)), ((-1, -1), (0, 1), (0, 0)), ((0, -1), (0, 0), (1, 1)), ((0, -1), (0, 0), (-1, -1)), ((-1, -1), (0, -1), (0, 0))]
def sB : Fin 12 → ZP := ![(1, 2), (2, 3), (1, 2), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3)]
def tr : ZV := ((0, 0), (0, 0), (0, 0))
/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB
end PDod

namespace POcta
def sA : Fin 8 → ZV := ![((2, 3), (2, 3), (2, 3)), ((2, 3), (2, 3), (-2, -3)), ((2, 3), (-2, -3), (2, 3)), ((2, 3), (-2, -3), (-2, -3)), ((-2, -3), (2, 3), (2, 3)), ((-2, -3), (2, 3), (-2, -3)), ((-2, -3), (-2, -3), (2, 3)), ((-2, -3), (-2, -3), (-2, -3))]
def sB : Fin 8 → ZP := ![(5, 8), (5, 8), (5, 8), (5, 8), (5, 8), (5, 8), (5, 8), (5, 8)]
def tr : ZV := ((0, 0), (0, 0), (0, 0))
def sP : Fin 6 → ZV := ![((1, 1), (0, 0), (0, 0)), ((-1, -1), (0, 0), (0, 0)), ((0, 0), (1, 1), (0, 0)), ((0, 0), (-1, -1), (0, 0)), ((0, 0), (0, 0), (1, 1)), ((0, 0), (0, 0), (-1, -1))]
/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB
end POcta

namespace PIco
def sA : Fin 20 → ZV := ![((1, 0), (1, 0), (1, 0)), ((0, 0), (0, 1), (-1, 1)), ((-1, 1), (0, 0), (0, 1)), ((1, -1), (0, 0), (0, 1)), ((-1, 0), (1, 0), (1, 0)), ((0, 1), (-1, 1), (0, 0)), ((0, 0), (0, 1), (1, -1)), ((1, 0), (1, 0), (-1, 0)), ((1, 0), (-1, 0), (1, 0)), ((0, 1), (1, -1), (0, 0)), ((-1, 0), (1, 0), (-1, 0)), ((-1, 1), (0, 0), (0, -1)), ((1, -1), (0, 0), (0, -1)), ((0, 0), (0, -1), (-1, 1)), ((1, 0), (-1, 0), (-1, 0)), ((0, 0), (0, -1), (1, -1)), ((-1, 0), (-1, 0), (1, 0)), ((0, -1), (-1, 1), (0, 0)), ((0, -1), (1, -1), (0, 0)), ((-1, 0), (-1, 0), (-1, 0))]
def sB : Fin 20 → ZP := ![(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
def tr : ZV := ((0, 0), (0, 0), (0, 0))
def sP : Fin 12 → ZV := ![((0, 0), (1, 0), (0, 1)), ((1, 0), (0, 1), (0, 0)), ((0, 1), (0, 0), (1, 0)), ((0, 0), (1, 0), (0, -1)), ((1, 0), (0, -1), (0, 0)), ((0, -1), (0, 0), (1, 0)), ((0, 0), (-1, 0), (0, 1)), ((-1, 0), (0, 1), (0, 0)), ((0, 1), (0, 0), (-1, 0)), ((0, 0), (-1, 0), (0, -1)), ((-1, 0), (0, -1), (0, 0)), ((0, -1), (0, 0), (-1, 0))]
/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB
end PIco

namespace PQ
def sA : Fin 4 → ZV := ![((1, 0), (1, 0), (0, 0)), ((1, 0), (0, 0), (1, 0)), ((0, 0), (1, 0), (1, 0)), ((-1, 0), (-1, 0), (-1, 0))]
def sB : Fin 4 → ZP := ![(2, 0), (2, 0), (2, 0), (1, 0)]
def tr : ZV := ((-1, 0), (-1, 0), (-1, 0))
/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB
end PQ

namespace PCapT0
def sA : Fin 4 → ZV := ![((-1, 0), (0, 0), (0, 0)), ((0, 1), (0, 1), (0, 1)), ((0, 1), (0, -1), (0, 1)), ((1, -1), (0, 0), (0, -1))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def tr : ZV := ((-1, 1), (0, 0), (0, 1))
/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB
end PCapT0

namespace PCapT1
def sA : Fin 4 → ZV := ![((1, 0), (0, 0), (0, 0)), ((0, -1), (0, 1), (0, 1)), ((0, -1), (0, -1), (0, 1)), ((-1, 1), (0, 0), (0, -1))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def tr : ZV := ((1, -1), (0, 0), (0, 1))
/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB
end PCapT1

/-- The cube of edge `φ`: corners `(±φ/2, ±φ/2, ±φ/2)`. -/
noncomputable def cubeφ : Set R3 := (1 / 2 : ℝ) • PCube.S
/-- Euclid's roof on the top face of `cubeφ`, pointing in: the face and the ridge `(0, ±1/2, (φ − 1)/2)`. -/
noncomputable def roof : Set R3 := (1 / 2 : ℝ) • PRoofzp.S
/-- The six roofs pointing in, one on each face of the cube (Euclid's orientation, as in the dodecahedron). -/
noncomputable def roofs : Fin 6 → Set R3 := ![PRoofxp.S, PRoofxm.S, PRoofyp.S, PRoofym.S, PRoofzp.S, PRoofzm.S]
/-- `S`, the Dogstar: the cube of edge `φ` minus its six roofs pointing in. -/
noncomputable def dogstar : Set R3 := (1 / 2 : ℝ) • (PCube.S \ ⋃ i, roofs i)
/-- The dodecahedron of edge 1: `(±φ/2)³` and the cyclic `(0, ±1/2, ±φ²/2)`. -/
noncomputable def dodeca : Set R3 := (1 / 2 : ℝ) • PDod.S
/-- The icosahedron of edge 1: the cyclic `½(0, ±1, ±φ)`. -/
noncomputable def icosa : Set R3 := (1 / 2 : ℝ) • PIco.S
/-- The octahedron `|x| + |y| + |z| ≤ φ²/2` of edge `L = φ²/√2`. -/
noncomputable def octaL : Set R3 := (1 / 2 : ℝ) • POcta.S
/-- `Q′`, the face pyramid of the tetrahedron of edge `L = φ²/√2`. -/
noncomputable def pieceQ' : Set R3 := (gold ^ 2 / 16) • PQ.S
/-- `A`, one Admiral Cap: the two tetrahedra from the corner `(0, 0, φ²/2)` of `octaL` to the two faces
`½(0, ±1, φ), ½(±φ, 0, 1)` of the icosahedron. -/
noncomputable def cap : Set R3 := (1 / 2 : ℝ) • (PCapT0.S ∪ PCapT1.S)

end AristotlesPyramid.Mix057

-- from R052.lean
namespace AristotlesPyramid

open Set MeasureTheory
open scoped Pointwise

def antNeg : Fin 6 → Fin 6 := ![4, 5, 3, 2, 0, 1]
def antRot : Fin 6 → Fin 6 := ![2, 0, 1, 5, 3, 4]
/-- Twice the three-fold rotation of Antonius (rows). -/
def R2 : Fin 3 → ZV := ![((1, -1), (0, 1), (1, 0)), ((0, -1), (-1, 0), (-1, 1)), ((1, 0), (1, -1), (0, 1))]
def R2app (p : ZV) : ZV := (zvDot (R2 0) p, zvDot (R2 1) p, zvDot (R2 2) p)

open AristotlesPyramid.VolA44Antonius in
/-- **Antonius is a trigonal antiprism** (in the frame of `VolA44Antonius`; `Antonius = (1/2) • sol (nR sA) (bR sB)`). -/
theorem antonius_antiprism :
    sol (nR sA) (bR sB) = convexHull ℝ (range (zcorn sP)) ∧
    (sol (nR sA) (bR sB)).extremePoints ℝ = range (zcorn sP) ∧
    (∀ j : Fin 8, ((List.finRange 6).filter fun k => decide (zvDot (sA j) (sP k) = sB j)).length = 3) ∧
    (∀ k : Fin 6, ((List.finRange 8).filter fun j => decide (zvDot (sA j) (sP k) = sB j)).length = 4) ∧
    (∀ k : Fin 6, (decide (zvDot (sA 0) (sP k) = sB 0) = decide (k.val < 3)) ∧
      (decide (zvDot (sA 6) (sP k) = sB 6) = decide (3 ≤ k.val))) ∧
    sA 6 = zvSmul (-1, 0) (sA 0) ∧ sB 6 = sB 0 ∧
    (∀ k, sP (antNeg k) = zvSmul (-1, 0) (sP k)) ∧
    (∀ i j : Fin 3, zvDot (R2 i) (R2 j) = if i = j then (4, 0) else (0, 0)) ∧
    (∀ k, R2app (sP k) = zvSmul (2, 0) (sP (antRot k))) ∧
    (∀ k : Fin 6, (k.val < 3 ↔ (antRot k).val < 3) ∧ antRot k ≠ k) := by
  exact Grp51.R052.antonius_antiprism

/-- **The icosahedral octet** (DICTO's F21): per octet cell (one octahedron of edge `L = φ²/√2`, two tetrahedra of edge `L`,
each tetrahedron four face pyramids `Q′`) the icosahedra (one of edge 1, two of edge `1/2`) take `(175 − 75√5)/12`. -/
theorem icosa_octet_density :
    (volume Mix057.icosa).toReal * (1 + 2 * (1 / 2) ^ 3) /
      ((volume Mix057.octaL).toReal + 2 * (4 * (volume Mix057.pieceQ').toReal)) = (175 - 75 * Real.sqrt 5) / 12 := by
  exact Grp51.R052.icosa_octet_density

/-- The dodecahedron of edge 1 has the volume of the cube of edge `φ` and six of Euclid's roofs. -/
theorem dodeca_cube_roofs : (volume Mix057.dodeca).toReal = (volume Mix057.cubeφ).toReal + 6 * (volume Mix057.roof).toReal := by
  exact Grp51.R052.dodeca_cube_roofs

/-- The Dogstar has the volume of the cube of edge `φ` less six roofs. -/
theorem dogstar_cube_roofs : (volume Mix057.dogstar).toReal = (volume Mix057.cubeφ).toReal - 6 * (volume Mix057.roof).toReal := by
  exact Grp51.R052.dogstar_cube_roofs

/-- **Dodecahedra on alternate cubes take `(5 + √5)/8` of space** (one dodecahedron of edge 1 per two cubes of edge `φ`). -/
theorem dodeca_dogstar_density : (volume Mix057.dodeca).toReal / (2 * (volume Mix057.cubeφ).toReal) = (5 + Real.sqrt 5) / 8 := by
  exact Grp51.R052.dodeca_dogstar_density

end AristotlesPyramid

-- from Pyramids.lean
namespace AristotlesPyramid.FacePyramids

open Real

/-- Points and vectors of space. -/
abbrev V3 := Fin 3 → ℝ

/-- The dot product. -/
def dot (u w : V3) : ℝ := u 0 * w 0 + u 1 * w 1 + u 2 * w 2

/-- The part of `V − P` perpendicular to `Q − P`, times `|Q − P|²`. -/
def perp (P Q V : V3) : V3 := fun i =>
  dot (Q - P) (Q - P) * (V i - P i) - dot (V - P) (Q - P) * (Q i - P i)

/-- The angle between two vectors. -/
noncomputable def ang (u w : V3) : ℝ := arccos (dot u w / (√(dot u u) * √(dot w w)))

/-- The dihedral angle along the line `PQ` between the half-planes through `R` and through `S`. -/
noncomputable def dihedral (P Q R S : V3) : ℝ := ang (perp P Q R) (perp P Q S)

/-- The squared distance. -/
def d2 (P Q : V3) : ℝ := dot (P - Q) (P - Q)

def cP : V3 := ![1, 1, 1]
def cQ : V3 := ![-1, 1, 1]
def cQ' : V3 := ![1, -1, 1]
def tP : V3 := ![1, -1, -1]
def tQ : V3 := ![-1, 1, -1]
def tQ' : V3 := ![-1, -1, 1]
def oP : V3 := ![1, 0, 0]
def oQ : V3 := ![0, 1, 0]
def oQ' : V3 := ![0, 0, 1]
noncomputable def dP : V3 := ![2, 2, 2]
noncomputable def dQ : V3 := ![√5 - 1, √5 + 1, 0]
noncomputable def dQ' : V3 := ![0, √5 - 1, √5 + 1]
noncomputable def dR : V3 := ![1 - √5, √5 + 1, 0]
noncomputable def iP : V3 := ![0, 2, 1 + √5]
noncomputable def iQ : V3 := ![0, -2, 1 + √5]
noncomputable def iQ' : V3 := ![1 + √5, 0, 2]

theorem C_baseDihedral : dihedral cP cQ cQ' 0 = π / 4 := by
  exact Rec078.C_baseDihedral

theorem C_sideDihedral : dihedral 0 cP cQ cQ' = 2 * π / 3 := by
  exact Rec078.C_sideDihedral

theorem T_baseDihedral : dihedral tP tQ tQ' 0 = arccos (1 / 3) / 2 := by
  exact Rec078.T_baseDihedral

theorem T_sideDihedral : dihedral 0 tP tQ tQ' = 2 * π / 3 := by
  exact Rec078.T_sideDihedral

theorem O_baseDihedral : dihedral oP oQ oQ' 0 = (π - arccos (1 / 3)) / 2 := by
  exact Rec078.O_baseDihedral

theorem O_sideDihedral : dihedral 0 oP oQ oQ' = π / 2 := by
  exact Rec078.O_sideDihedral

/-- four corners of the pentagon of the dodecahedron's face: all at the same distance from the centre, and the three
consecutive sides dQ′–dP–dQ–dR are equal (edge `2/φ`, doubled: squared `24 − 8√5`) -/
theorem D_face : dot dP dP = 12 ∧ dot dQ dQ = 12 ∧ dot dQ' dQ' = 12 ∧ dot dR dR = 12 ∧
    d2 dP dQ = 24 - 8 * √5 ∧ d2 dP dQ' = 24 - 8 * √5 ∧ d2 dQ dR = 24 - 8 * √5 := by
  exact Rec078.D_face

theorem D_baseDihedral : dihedral dP dQ dR 0 = arccos (-1 / √5) / 2 := by
  exact Rec078.D_baseDihedral

theorem D_sideDihedral : dihedral 0 dP dQ dQ' = 2 * π / 3 := by
  exact Rec078.D_sideDihedral

theorem I_face : d2 iP iQ = 16 ∧ d2 iP iQ' = 16 ∧ d2 iQ iQ' = 16 ∧
    dot iP iP = 10 + 2 * √5 ∧ dot iQ iQ = 10 + 2 * √5 ∧ dot iQ' iQ' = 10 + 2 * √5 := by
  exact Rec078.I_face

theorem I_baseDihedral : dihedral iP iQ iQ' 0 = arccos (-√5 / 3) / 2 := by
  exact Rec078.I_baseDihedral

theorem I_sideDihedral : dihedral 0 iP iQ iQ' = 2 * π / 5 := by
  exact Rec078.I_sideDihedral

-- from RhomboSplit.lean
/-- **The golden rhombus angle** (Corollary 3): the lines from the icosahedron's centre to the three corners of a
face meet pairwise at `arccos (1/√5)`. -/
theorem I_goldenAngle : ang iP iQ = arccos (1 / √5) ∧ ang iP iQ' = arccos (1 / √5) ∧
    ang iQ iQ' = arccos (1 / √5) := by
  exact Rec078.I_goldenAngle

end AristotlesPyramid.FacePyramids

namespace AristotlesPyramid

open Set MeasureTheory Module
open scoped RealInnerProductSpace Real Pointwise

-- from Dehn2Poly.lean
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A convex polytope: a bounded intersection of finitely many closed half-spaces. -/
def IsPoly (P : Set E) : Prop :=
  Bornology.IsBounded P ∧ ∃ (ι : Type) (_ : Fintype ι) (a : ι → E) (b : ι → ℝ), P = sol a b

end

-- from Dehn2Local.lean
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The cone of directions that stay in `P` near the point `x` of `P` (empty when `x ∉ P`). -/
def tcone (P : Set E) (x : E) : Set E := {v | x ∈ P ∧ ∃ t : ℝ, 0 < t ∧ x + t • v ∈ P}

/-- The span of the directions `v` of a cone for which `-v` is in the cone too. -/
def linSpace (T : Set E) : Submodule ℝ E := Submodule.span ℝ {v | v ∈ T ∧ -v ∈ T}

/-- The part of the cone `T` inside the open unit disc of the space perpendicular to `K`. -/
def wedgeSet (T : Set E) (K : Submodule ℝ E) : Set Kᗮ := {w | (w : E) ∈ T ∧ ‖w‖ < 1}

/-- The angle of the cone `T` around the line `K`: 2π × area(T ∩ unit disc of Kᗮ) / area(unit disc of Kᗮ). -/
noncomputable def wedgeAngle (T : Set E) (K : Submodule ℝ E) : ℝ :=
  2 * Real.pi * ((volume (wedgeSet T K)).toReal / (volume (Metric.ball (0 : Kᗮ) 1)).toReal)

end

-- from Lemma2.lean

/-- **A tiling of space by convex polytopes.** -/
structure ConvexTiling (ι : Type*) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The tiles. -/
  P : ι → Set E
  poly : ∀ i, IsPoly (P i)
  nonempty_interior : ∀ i, (interior (P i)).Nonempty
  cover : ∀ x, ∃ i, x ∈ P i
  disjoint : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))
  locallyFinite : LocallyFinite P

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = 3)]

/-- `θ` is a dihedral angle of `P`, read from the set at an edge point. -/
def EdgeAngle (P : Set E) (θ : ℝ) : Prop :=
  ∃ x ∈ P, finrank ℝ (linSpace (tcone P x)) = 1 ∧ wedgeAngle (tcone P x) (linSpace (tcone P x)) = θ

end

-- from Pieces.lean
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `Q` is a similar copy of `S`: the image of a positive scaling of `S` under a rigid motion (reflections
allowed). -/
def SimilarCopy (Q S : Set E) : Prop := ∃ (g : E ≃ᵃⁱ[ℝ] E) (c : ℝ), 0 < c ∧ Q = g '' (c • S)

end

-- from Weights.lean

/-- A convex piece whose dihedral angles, read from the set, are nonnegative rational multiples of π. -/
def RationalAngles (P : Set R3) : Prop := ∀ θ, EdgeAngle P θ → ∃ q : ℚ, 0 ≤ q ∧ θ = q * π

-- from GenPyrC.lean
/-- Outward face normals. -/
noncomputable def pyrCN : Fin 5 → R3 :=
  ![!₂[1, 0, 0], !₂[(-2), 2, 0], !₂[(-2), 0, 2], !₂[(-2), 0, (-2)],
    !₂[(-2), (-2), 0]]
/-- Offsets. -/
noncomputable def pyrCB : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
/-- The solid. -/
def pyrCSet : Set R3 := sol pyrCN pyrCB

-- from GenPyrT.lean
/-- Outward face normals. -/
noncomputable def pyrTN : Fin 4 → R3 :=
  ![!₂[(-1), (-1), (-1)], !₂[2, 2, 0], !₂[2, 0, 2], !₂[0, 2, 2]]
/-- Offsets. -/
noncomputable def pyrTB : Fin 4 → ℝ := ![1, 0, 0, 0]
/-- The solid. -/
def pyrTSet : Set R3 := sol pyrTN pyrTB

-- from GenPyrO.lean
/-- Outward face normals. -/
noncomputable def pyrON : Fin 4 → R3 :=
  ![!₂[1, 1, 1], !₂[0, 0, (-1)], !₂[0, (-1), 0], !₂[(-1), 0, 0]]
/-- Offsets. -/
noncomputable def pyrOB : Fin 4 → ℝ := ![1, 0, 0, 0]
/-- The solid. -/
def pyrOSet : Set R3 := sol pyrON pyrOB

-- from GenPyrD.lean
/-- Outward face normals. -/
noncomputable def pyrDN : Fin 6 → R3 :=
  ![!₂[0, 2, (1 + √5)], !₂[4, (-2 + 2 * √5), (-2 - 2 * √5)], !₂[(2 + 2 * √5), (-4), (2 - 2 * √5)], !₂[(-4), (-2 + 2 * √5), (-2 - 2 * √5)],
    !₂[(-2 - 2 * √5), (-4), (2 - 2 * √5)], !₂[0, (-8), 0]]
/-- Offsets. -/
noncomputable def pyrDB : Fin 6 → ℝ := ![(6 + 2 * √5), 0, 0, 0, 0, 0]
/-- The solid. -/
def pyrDSet : Set R3 := sol pyrDN pyrDB

-- from GenPyrI.lean
/-- Outward face normals. -/
noncomputable def pyrIN : Fin 4 → R3 :=
  ![!₂[2, 2, 2], !₂[(-4), (-6 - 2 * √5), (2 + 2 * √5)], !₂[(-6 - 2 * √5), (2 + 2 * √5), (-4)], !₂[(2 + 2 * √5), (-4), (-6 - 2 * √5)]]
/-- Offsets. -/
noncomputable def pyrIB : Fin 4 → ℝ := ![(6 + 2 * √5), 0, 0, 0]
/-- The solid. -/
def pyrISet : Set R3 := sol pyrIN pyrIB

-- from Main.lean

/-- The five face pyramids: 0 cube, 1 tetrahedron, 2 octahedron, 3 dodecahedron, 4 icosahedron (the Cleo-Icos). -/
def facePyr : Fin 5 → Set R3 := ![pyrCSet, pyrTSet, pyrOSet, pyrDSet, pyrISet]

/-- A set `U` of face pyramids fills space: some tiling of 3-space by convex polytopes has every tile a similar
copy of a pyramid of `U`, and uses every pyramid of `U`. -/
def FillsSpace (U : Finset (Fin 5)) : Prop :=
  ∃ (ι : Type) (T : ConvexTiling ι R3), (∀ i, ∃ k ∈ U, SimilarCopy (T.P i) (facePyr k)) ∧
    ∀ k ∈ U, ∃ i, SimilarCopy (T.P i) (facePyr k)

-- from Angles.lean
/-- **Lemma 2 of the paper.** `π`, `α = arccos (1/3)`, `θ_D = arccos (−1/√5)` and `θ_I = arccos (−√5/3)` are
linearly independent over ℚ. -/
theorem angles_independent : LinearIndependent ℚ
    ![Real.pi, Real.arccos (1 / 3), Real.arccos (-1 / √5), Real.arccos (-√5 / 3)] := by
  exact FacePyr.angles_independent

-- from Main.lean
/-- **Lemma 1 of the paper (angles round an edge).** In a tiling of 3-space by convex polytopes, at a point `x` of
an edge of a tile (the directions staying in the tile with their opposites span a line), there are finitely many
tiles `J`, containing the tile, with angles `ω j` adding up to `2π`, where the tile's own angle is its wedge angle
at `x` and each other angle is a dihedral angle of that tile (its wedge angle at a point of an edge), `π` (a tile
with `x` inside a face) or `2π`. -/
theorem angles_round_an_edge {ι : Type*} (T : ConvexTiling ι R3) {i : ι} {x : R3} (hx : x ∈ T.P i)
    (h1 : finrank ℝ (linSpace (tcone (T.P i) x)) = 1) :
    ∃ (J : Finset ι) (ω : ι → ℝ), i ∈ J ∧
      ω i = wedgeAngle (tcone (T.P i) x) (linSpace (tcone (T.P i) x)) ∧
      (∀ j ∈ J, (∃ y ∈ T.P j, finrank ℝ (linSpace (tcone (T.P j) y)) = 1 ∧
          ω j = wedgeAngle (tcone (T.P j) y) (linSpace (tcone (T.P j) y))) ∨
        ω j = Real.pi ∨ ω j = 2 * Real.pi) ∧
      ∑ j ∈ J, ω j = 2 * Real.pi := by
  exact FacePyr.angles_round_an_edge ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩ hx h1

-- from Main.lean
/-- **Table 1, cube pyramid**: its dihedral angles, read from the set, are `π/4` and `2π/3`. -/
theorem pyrC_angles (θ : ℝ) : EdgeAngle pyrCSet θ ↔ θ = Real.pi / 4 ∨ θ = 2 * Real.pi / 3 := by
  exact FacePyr.pyrC_angles θ

-- from Main.lean
/-- **Table 1, tetrahedron pyramid**: `arccos (1/3) / 2` and `2π/3`. -/
theorem pyrT_angles (θ : ℝ) : EdgeAngle pyrTSet θ ↔ θ = Real.arccos (1 / 3) / 2 ∨ θ = 2 * Real.pi / 3 := by
  exact FacePyr.pyrT_angles θ

-- from Main.lean
/-- **Table 1, octahedron pyramid**: `(π − arccos (1/3)) / 2` and `π/2`. -/
theorem pyrO_angles (θ : ℝ) :
    EdgeAngle pyrOSet θ ↔ θ = (Real.pi - Real.arccos (1 / 3)) / 2 ∨ θ = Real.pi / 2 := by
  exact FacePyr.pyrO_angles θ

-- from Main.lean
/-- **Table 1, dodecahedron pyramid**: `arccos (−1/√5) / 2` and `2π/3`. -/
theorem pyrD_angles (θ : ℝ) : EdgeAngle pyrDSet θ ↔ θ = Real.arccos (-1 / √5) / 2 ∨ θ = 2 * Real.pi / 3 := by
  exact FacePyr.pyrD_angles θ

-- from Main.lean
/-- **Table 1, icosahedron pyramid (the Cleo-Icos)**: `arccos (−√5/3) / 2` and `2π/5`. -/
theorem pyrI_angles (θ : ℝ) : EdgeAngle pyrISet θ ↔ θ = Real.arccos (-√5 / 3) / 2 ∨ θ = 2 * Real.pi / 5 := by
  exact FacePyr.pyrI_angles θ

-- from Main.lean
/-- **Antonius's dihedral angles** (Corollary 3): the angles occurring are exactly `π − θ_I/2`, with
`θ_I = arccos (−√5/3)`, and `3π/5` (108°); which edges carry which is `antonius_edges`. -/
theorem antonius_angles (θ : ℝ) :
    EdgeAngle Antonius θ ↔ θ = Real.pi - Real.arccos (-√5 / 3) / 2 ∨ θ = 3 * Real.pi / 5 := by
  exact FacePyr.antonius_angles θ

-- from Main.lean
/-- **Main theorem (a).** In every tiling of 3-space by similar copies of the five face pyramids (and convex
pieces whose dihedral angles are rational multiples of π), no tile is a dodecahedron or an icosahedron pyramid. -/
theorem main_theorem_a {ι : Type*} (T : ConvexTiling ι R3)
    (hk : ∀ i, (∃ k, SimilarCopy (T.P i) (facePyr k)) ∨ RationalAngles (T.P i)) (i : ι) :
    ¬ SimilarCopy (T.P i) pyrDSet ∧ ¬ SimilarCopy (T.P i) pyrISet := by
  exact FacePyr.main_theorem_a ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩ hk i

-- from Main.lean
/-- **Main theorem (b).** In every such tiling, tetrahedron pyramids occur if and only if octahedron pyramids
occur. -/
theorem main_theorem_b {ι : Type*} (T : ConvexTiling ι R3)
    (hk : ∀ i, (∃ k, SimilarCopy (T.P i) (facePyr k)) ∨ RationalAngles (T.P i)) :
    (∃ i, SimilarCopy (T.P i) pyrTSet) ↔ (∃ i, SimilarCopy (T.P i) pyrOSet) := by
  exact FacePyr.main_theorem_b ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩ hk

-- from Main.lean
/-- **Main theorem, "only if".** A non-empty set of the five face pyramids that fills space is `{C}`, `{T, O}` or
`{C, T, O}` (0 cube, 1 tetrahedron, 2 octahedron). -/
theorem main_theorem_only_if (U : Finset (Fin 5)) (hU : U.Nonempty) (h : FillsSpace U) :
    U = {0} ∨ U = {1, 2} ∨ U = {0, 1, 2} := by
  obtain ⟨ι, T, h1, h2⟩ := h
  exact FacePyr.main_theorem_only_if U hU ⟨ι, ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩, h1, h2⟩

-- from Main.lean
/-- **Corollary 1, alone.** A single face pyramid that fills space alone is the cube's. -/
theorem corollary1_alone (k : Fin 5) (h : FillsSpace {k}) : k = 0 := by
  obtain ⟨ι, T, h1, h2⟩ := h
  exact FacePyr.corollary1_alone k ⟨ι, ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩, h1, h2⟩

-- from Main.lean
/-- **Corollary 1, pairs.** Two different face pyramids that fill space together are the tetrahedron's and the
octahedron's. -/
theorem corollary1_pairs (k l : Fin 5) (hkl : k ≠ l) (h : FillsSpace {k, l}) :
    ({k, l} : Finset (Fin 5)) = {1, 2} := by
  obtain ⟨ι, T, h1, h2⟩ := h
  exact FacePyr.corollary1_pairs k l hkl ⟨ι, ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩, h1, h2⟩

-- from Fill.lean

/-- `U` fills space with congruent copies (mirror images allowed) of the pyramids `c k • facePyr k`, one size for
each kind: some tiling of 3-space by convex polytopes has every tile the image of `c k • facePyr k` under a rigid
motion for some `k ∈ U`, and uses every pyramid of `U`. -/
def FillsSpaceAt (U : Finset (Fin 5)) (c : Fin 5 → ℝ) : Prop :=
  ∃ (ι : Type) (T : ConvexTiling ι R3), (∀ i, ∃ k ∈ U, ∃ g : R3 ≃ᵃⁱ[ℝ] R3, T.P i = g '' (c k • facePyr k)) ∧
    ∀ k ∈ U, ∃ i, ∃ g : R3 ≃ᵃⁱ[ℝ] R3, T.P i = g '' (c k • facePyr k)

-- from Fill.lean
/-- **`{C}` fills space**: six cube pyramids make a cube, and cubes fill space. -/
theorem fills_C : FillsSpaceAt {0} ![1 / 2, 1 / 2, 1, 1, 1] := by
  obtain ⟨ι, T, h1, h2⟩ := FacePyr.fills_C
  exact ⟨ι, ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩, h1, h2⟩

-- from Fill.lean
/-- **`{T, O}` fills space**: the octet of regular tetrahedra and octahedra, each cut from its centre into its face
pyramids. -/
theorem fills_TO : FillsSpaceAt {1, 2} ![1 / 2, 1 / 2, 1, 1, 1] := by
  obtain ⟨ι, T, h1, h2⟩ := FacePyr.fills_TO
  exact ⟨ι, ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩, h1, h2⟩

-- from Fill.lean
/-- **`{C, T, O}` fills space**: the octet cut from its centres below the plane `z = 0`, unit cubes cut into cube
pyramids above it. -/
theorem fills_CTO : FillsSpaceAt {0, 1, 2} ![1 / 2, 1 / 2, 1, 1, 1] := by
  obtain ⟨ι, T, h1, h2⟩ := FacePyr.fills_CTO
  exact ⟨ι, ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩, h1, h2⟩

-- from Fill.lean
/-- **Main theorem.** A non-empty set of the five face pyramids fills space if and only if it is `{C}`, `{T, O}`
or `{C, T, O}` (0 cube, 1 tetrahedron, 2 octahedron). -/
theorem main_theorem (U : Finset (Fin 5)) (hU : U.Nonempty) :
    FillsSpace U ↔ U = {0} ∨ U = {1, 2} ∨ U = {0, 1, 2} := by
  constructor
  · rintro ⟨ι, T, h1, h2⟩
    exact (FacePyr.main_theorem U hU).1 ⟨ι, ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩, h1, h2⟩
  · intro h
    obtain ⟨ι, T, h1, h2⟩ := (FacePyr.main_theorem U hU).2 h
    exact ⟨ι, ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩, h1, h2⟩

-- from Fill.lean
/-- **Corollary 1, alone.** A single face pyramid fills space alone if and only if it is the cube's. -/
theorem corollary1_alone_iff (k : Fin 5) : FillsSpace {k} ↔ k = 0 := by
  constructor
  · rintro ⟨ι, T, h1, h2⟩
    exact (FacePyr.corollary1_alone_iff k).1 ⟨ι, ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩, h1, h2⟩
  · intro h
    obtain ⟨ι, T, h1, h2⟩ := (FacePyr.corollary1_alone_iff k).2 h
    exact ⟨ι, ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩, h1, h2⟩

-- from Fill.lean
/-- **Corollary 1, pairs.** Two different face pyramids fill space together if and only if they are the
tetrahedron's and the octahedron's. -/
theorem corollary1_pairs_iff (k l : Fin 5) (hkl : k ≠ l) :
    FillsSpace {k, l} ↔ ({k, l} : Finset (Fin 5)) = {1, 2} := by
  constructor
  · rintro ⟨ι, T, h1, h2⟩
    exact (FacePyr.corollary1_pairs_iff k l hkl).1 ⟨ι, ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩, h1, h2⟩
  · intro h
    obtain ⟨ι, T, h1, h2⟩ := (FacePyr.corollary1_pairs_iff k l hkl).2 h
    exact ⟨ι, ⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩, h1, h2⟩

-- from RhomboSplit.lean

/-- The corner `v₁ = (0, 1, φ)` of a face of the icosahedron of edge 2. -/
noncomputable def icoV1 : R3 := !₂[0, 1, gold]
/-- The corner `v₂ = (0, −1, φ)`. -/
noncomputable def icoV2 : R3 := !₂[0, -1, gold]
/-- The corner `v₃ = (φ, 0, 1)`. -/
noncomputable def icoV3 : R3 := !₂[gold, 0, 1]
/-- The long diagonal `v₁ + v₂ + v₃` of the golden rhombohedron. -/
noncomputable def rhomboDiag : R3 := icoV1 + icoV2 + icoV3
/-- The normal of the cutting planes: `⟪cutN, a v₁ + b v₂ + c v₃⟫ = a + b + c` (`rhombo_coords`). -/
noncomputable def cutN : R3 := !₂[2 * gold - 3, 0, gold - 1]
/-- The golden rhombohedron with its sharp corner at the icosahedron's centre: `Rhombo` translated by `½(v₁ + v₂ + v₃)`. -/
noncomputable def rhomboAt0 : Set R3 := ((1 / 2 : ℝ) • rhomboDiag) +ᵥ Rhombo
/-- The Cleo-Icos at the sharp corner `0`: `Cleo` translated by `¼(v₁ + v₂ + v₃)`. -/
noncomputable def cleoAt0 : Set R3 := ((1 / 4 : ℝ) • rhomboDiag) +ᵥ Cleo
/-- Antonius in the middle: `Antonius` translated by `½(v₁ + v₂ + v₃)`. -/
noncomputable def antoniusMid : Set R3 := ((1 / 2 : ℝ) • rhomboDiag) +ᵥ Antonius
/-- The Cleo-Icos at the far sharp corner `v₁ + v₂ + v₃`: `Cleo` reflected in the centre and translated by
`¾(v₁ + v₂ + v₃)`. -/
noncomputable def cleoFar : Set R3 := ((3 / 4 : ℝ) • rhomboDiag) +ᵥ -Cleo

/-- **Coordinates along `v₁, v₂, v₃`.** `⟪cutN, x⟫` is `x + y + z` in coordinates along the three lines from the
centre to the corners `v₁, v₂, v₃` of a face, and the placed golden rhombohedron is the set of points with all three
coordinates in `[0, 1]`. -/
theorem rhombo_coords :
    (∀ a b c : ℝ, ⟪cutN, a • icoV1 + b • icoV2 + c • icoV3⟫ = a + b + c) ∧
    rhomboAt0 = {x | ∃ a b c : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
      x = a • icoV1 + b • icoV2 + c • icoV3} := by
  exact FacePyr.rhombo_coords

/-- **Corollary 3: the cut of the golden rhombohedron.** The planes `x + y + z = 1` and `x + y + z = 2` (in coordinates
along `v₁, v₂, v₃`, `rhombo_coords`) cut the golden rhombohedron `rhomboAt0` into the Cleo-Icos `cleoAt0` at the sharp
corner `0`, Antonius `antoniusMid` in the middle and the Cleo-Icos `cleoFar` at the far sharp corner (each a translate,
the last of the point reflection, of `Cleo` and `Antonius`); the three pieces make up the rhombohedron, with pairwise
disjoint interiors. -/
theorem rhombo_split :
    cleoAt0 = rhomboAt0 ∩ {x | ⟪cutN, x⟫ ≤ 1} ∧
    antoniusMid = rhomboAt0 ∩ {x | 1 ≤ ⟪cutN, x⟫ ∧ ⟪cutN, x⟫ ≤ 2} ∧
    cleoFar = rhomboAt0 ∩ {x | 2 ≤ ⟪cutN, x⟫} ∧
    rhomboAt0 = cleoAt0 ∪ antoniusMid ∪ cleoFar ∧
    Disjoint (interior cleoAt0) (interior antoniusMid) ∧ Disjoint (interior antoniusMid) (interior cleoFar) ∧
    Disjoint (interior cleoAt0) (interior cleoFar) := by
  exact FacePyr.rhombo_split

-- from GoldenTiling.lean
/-- **Corollary 3: the Cleo-Icos and Antonius fill space, two to one.** Some tiling of 3-space by convex polytopes has,
for each `n ∈ ℤ³`, the three tiles `⟨n, 0⟩`, `⟨n, 1⟩`, `⟨n, 2⟩`: a translate of `Cleo`, a translate of `Antonius` and a
translate of the point reflection `-Cleo` (the golden rhombohedra of a lattice, each cut by `rhombo_split`). -/
theorem cleo_antonius_fill : ∃ T : ConvexTiling (Σ _ : ℤ × ℤ × ℤ, Fin 3) R3, ∀ n : ℤ × ℤ × ℤ,
    (∃ t : R3, T.P ⟨n, 0⟩ = t +ᵥ Cleo) ∧ (∃ t : R3, T.P ⟨n, 1⟩ = t +ᵥ Antonius) ∧
    (∃ t : R3, T.P ⟨n, 2⟩ = t +ᵥ -Cleo) := by
  obtain ⟨T, hT⟩ := FacePyr.cleo_antonius_fill
  exact ⟨⟨T.P, T.poly, T.nonempty_interior, T.cover, T.disjoint, T.locallyFinite⟩, hT⟩

-- from Dehn5Edges.lean
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The data of a bounded convex solid with its corners and edges: faces `m` with outward normals `n m` and
offsets `b m`, corners `p k`, and for each edge `e` its two faces `fi e`, `fj e` and its two corners
`p (vk e)`, `p (vl e)`. -/
structure IsEdgeData {ι κ ε : Type} (n : ι → E) (b : ι → ℝ) (p : κ → E) (fi fj : ε → ι) (vk vl : ε → κ) :
    Prop where
  /-- The solid is bounded. -/
  bounded : Bornology.IsBounded (sol n b)
  /-- The corners are points of the solid. -/
  corner_mem : ∀ k, p k ∈ sol n b
  /-- At least three faces pass through every corner. -/
  corner_three : ∀ k, ∃ m₁ m₂ m₃, m₁ ≠ m₂ ∧ m₁ ≠ m₃ ∧ m₂ ≠ m₃ ∧
    ⟪n m₁, p k⟫ = b m₁ ∧ ⟪n m₂, p k⟫ = b m₂ ∧ ⟪n m₃, p k⟫ = b m₃
  /-- The two faces of an edge are different. -/
  faces_ne : ∀ e, fi e ≠ fj e
  /-- Different edges have different pairs of faces. -/
  faces_inj : ∀ e e', ({fi e, fj e} : Set ι) = {fi e', fj e'} → e = e'
  /-- The two corners of an edge lie on its two faces. -/
  tight : ∀ e, ⟪n (fi e), p (vk e)⟫ = b (fi e) ∧ ⟪n (fi e), p (vl e)⟫ = b (fi e) ∧
    ⟪n (fj e), p (vk e)⟫ = b (fj e) ∧ ⟪n (fj e), p (vl e)⟫ = b (fj e)
  /-- Every other face misses one of the two corners of the edge. -/
  other : ∀ e m, m ≠ fi e → m ≠ fj e → ⟪n m, p (vk e)⟫ < b m ∨ ⟪n m, p (vl e)⟫ < b m
  /-- A point of the solid on two different faces lies on the closed segment of an edge with these two faces,
  or is a corner. -/
  cover : ∀ x ∈ sol n b, ∀ i j, i ≠ j → ⟪n i, x⟫ = b i → ⟪n j, x⟫ = b j →
    (∃ e, ({i, j} : Set ι) = {fi e, fj e} ∧ x ∈ segment ℝ (p (vk e)) (p (vl e))) ∨ ∃ k, x = p k

end

-- from GenPyrC.lean
/-- The 8 edges: the two faces of each edge and its two corners. -/
def pyrCFi : Fin 8 → Fin 5 :=
  ![0, 0, 0, 0, 1, 1, 2, 3]
def pyrCFj : Fin 8 → Fin 5 :=
  ![1, 2, 3, 4, 2, 3, 4, 4]
-- from GenPyrT.lean
/-- The 6 edges: the two faces of each edge and its two corners. -/
def pyrTFi : Fin 6 → Fin 4 :=
  ![0, 0, 0, 1, 1, 2]
def pyrTFj : Fin 6 → Fin 4 :=
  ![1, 2, 3, 2, 3, 3]
-- from GenPyrO.lean
/-- The 6 edges: the two faces of each edge and its two corners. -/
def pyrOFi : Fin 6 → Fin 4 :=
  ![0, 0, 0, 1, 1, 2]
def pyrOFj : Fin 6 → Fin 4 :=
  ![1, 2, 3, 2, 3, 3]
-- from GenPyrD.lean
/-- The 10 edges: the two faces of each edge and its two corners. -/
def pyrDFi : Fin 10 → Fin 6 := ![0, 0, 0, 0, 0, 1, 1, 2, 3, 4]
def pyrDFj : Fin 10 → Fin 6 := ![1, 2, 3, 4, 5, 2, 3, 5, 4, 5]
-- from GenPyrI.lean
/-- The 6 edges: the two faces of each edge and its two corners. -/
def pyrIFi : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def pyrIFj : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
-- from GenAnt.lean
/-- Outward face normals. -/
noncomputable def antN : Fin 8 → R3 :=
  ![!₂[(4 - 4 * √5), 0, (-4 - 4 * √5)], !₂[(-4 - 4 * √5), 0, 0], !₂[4, (6 + 2 * √5), (-2 - 2 * √5)], !₂[(-4), (6 + 2 * √5), (2 + 2 * √5)],
    !₂[(-4), (-6 - 2 * √5), (2 + 2 * √5)], !₂[4, (-6 - 2 * √5), (-2 - 2 * √5)], !₂[(-4 + 4 * √5), 0, (4 + 4 * √5)], !₂[(4 + 4 * √5), 0, 0]]
/-- Offsets. -/
noncomputable def antB : Fin 8 → ℝ := ![(24 + 8 * √5), (24 + 8 * √5), (24 + 8 * √5), (24 + 8 * √5), (24 + 8 * √5), (24 + 8 * √5), (24 + 8 * √5), (24 + 8 * √5)]
/-- The 12 edges: the two faces of each edge and its two corners. -/
def antFi : Fin 12 → Fin 8 :=
  ![0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 6]
def antFj : Fin 12 → Fin 8 :=
  ![1, 2, 5, 3, 4, 3, 7, 6, 5, 6, 7, 7]

-- from Edges.lean

/-- The solid `sol N B` has exactly the edges `k`, the edge `k` between the faces `fi k` and `fj k` (edge data with
some corners), and its dihedral angle along edge `k` is `θ k`. -/
def EdgeAngles {m e : ℕ} (N : Fin m → R3) (B : Fin m → ℝ) (fi fj : Fin e → Fin m) (θ : Fin e → ℝ) : Prop :=
  (∃ (κ : Type) (p : κ → R3) (vk vl : Fin e → κ), IsEdgeData N B p fi fj vk vl) ∧
    ∀ k, Real.pi - InnerProductGeometry.angle (N (fi k)) (N (fj k)) = θ k

/-- **Table 1, the edges**: in each face pyramid (base face `0`) the base edges carry half the solid's dihedral angle
and the side edges `360°/q`; the cube's pyramid has 4 of each, the tetrahedron's 3, the octahedron's 3, the
dodecahedron's 5, the icosahedron's 3. -/
theorem table1_edges :
    EdgeAngles pyrCN pyrCB pyrCFi pyrCFj (fun k => if pyrCFi k = 0 then Real.pi / 4 else 2 * Real.pi / 3) ∧
    EdgeAngles pyrTN pyrTB pyrTFi pyrTFj
      (fun k => if pyrTFi k = 0 then Real.arccos (1 / 3) / 2 else 2 * Real.pi / 3) ∧
    EdgeAngles pyrON pyrOB pyrOFi pyrOFj
      (fun k => if pyrOFi k = 0 then (Real.pi - Real.arccos (1 / 3)) / 2 else Real.pi / 2) ∧
    EdgeAngles pyrDN pyrDB pyrDFi pyrDFj
      (fun k => if pyrDFi k = 0 then Real.arccos (-1 / √5) / 2 else 2 * Real.pi / 3) ∧
    EdgeAngles pyrIN pyrIB pyrIFi pyrIFj
      (fun k => if pyrIFi k = 0 then Real.arccos (-√5 / 3) / 2 else 2 * Real.pi / 5) ∧
    ((List.finRange 8).filter (pyrCFi · = 0)).length = 4 ∧ ((List.finRange 6).filter (pyrTFi · = 0)).length = 3 ∧
    ((List.finRange 6).filter (pyrOFi · = 0)).length = 3 ∧ ((List.finRange 10).filter (pyrDFi · = 0)).length = 5 ∧
    ((List.finRange 6).filter (pyrIFi · = 0)).length = 3 := by
  have cv : ∀ {m e : ℕ} {κ : Type} {N : Fin m → R3} {B : Fin m → ℝ} {p : κ → R3} {fi fj : Fin e → Fin m}
      {vk vl : Fin e → κ}, DehnCanon.Library.IsEdgeData N B p fi fj vk vl → IsEdgeData N B p fi fj vk vl :=
    fun h => ⟨h.bounded, h.corner_mem, h.corner_three, h.faces_ne, h.faces_inj, h.tight, h.other, h.cover⟩
  have ce : ∀ {m e : ℕ} {N : Fin m → R3} {B : Fin m → ℝ} {fi fj : Fin e → Fin m} {θ : Fin e → ℝ},
      FacePyr.EdgeAngles N B fi fj θ → EdgeAngles N B fi fj θ :=
    fun ⟨⟨κ, p, vk, vl, h⟩, h2⟩ => ⟨⟨κ, p, vk, vl, cv h⟩, h2⟩
  obtain ⟨a, b, c, d, e, f⟩ := FacePyr.table1_edges
  exact ⟨ce a, ce b, ce c, ce d, ce e, f⟩

/-- **Antonius's edges** (Corollary 3): `Antonius` is `(1/4) • sol antN antB`, whose 12 edges carry `π − θ_I/2`,
`θ_I = arccos(−√5/3)`, on the two parallel faces `0` and `6` (the triangles of the antiprism) and `3π/5` (108°) on
the zigzag edges between them: 6 triangle edges and 6 zigzag edges, and every face has 3 edges. -/
theorem antonius_edges :
    Antonius = (1 / 4 : ℝ) • sol antN antB ∧
    EdgeAngles antN antB antFi antFj (fun k => if antFi k = 0 ∨ antFi k = 6 ∨ antFj k = 0 ∨ antFj k = 6 then
      Real.pi - Real.arccos (-√5 / 3) / 2 else 3 * Real.pi / 5) ∧
    ((List.finRange 12).filter (fun k => antFi k = 0 ∨ antFi k = 6 ∨ antFj k = 0 ∨ antFj k = 6)).length = 6 ∧
    ((List.finRange 12).filter (fun k => ¬ (antFi k = 0 ∨ antFi k = 6 ∨ antFj k = 0 ∨ antFj k = 6))).length = 6 ∧
    ∀ f : Fin 8, ((List.finRange 12).filter (fun k => antFi k = f ∨ antFj k = f)).length = 3 := by
  have cv : ∀ {m e : ℕ} {κ : Type} {N : Fin m → R3} {B : Fin m → ℝ} {p : κ → R3} {fi fj : Fin e → Fin m}
      {vk vl : Fin e → κ}, DehnCanon.Library.IsEdgeData N B p fi fj vk vl → IsEdgeData N B p fi fj vk vl :=
    fun h => ⟨h.bounded, h.corner_mem, h.corner_three, h.faces_ne, h.faces_inj, h.tight, h.other, h.cover⟩
  have ce : ∀ {m e : ℕ} {N : Fin m → R3} {B : Fin m → ℝ} {fi fj : Fin e → Fin m} {θ : Fin e → ℝ},
      FacePyr.EdgeAngles N B fi fj θ → EdgeAngles N B fi fj θ :=
    fun ⟨⟨κ, p, vk, vl, h⟩, h2⟩ => ⟨⟨κ, p, vk, vl, cv h⟩, h2⟩
  obtain ⟨a, b, c⟩ := FacePyr.antonius_edges
  exact ⟨a, ce b, c⟩

-- from Fill.lean
/-- Sign changes of coordinates. -/
noncomputable def flipL (s : Fin 3 → Bool) : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if s i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
/-- A permutation of coordinates. -/
noncomputable def permL (e : Equiv.Perm (Fin 3)) : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

-- from AdmiralCaps.lean
/-- The cyclic permutation `(x, y, z) ↦ (z, x, y)`. -/
noncomputable def cycL : R3 ≃ₗᵢ[ℝ] R3 := permL (finRotate 3)
/-- The isometries taking the cap at `+z` to the caps at `−z, +x, −x, +y, −y`. -/
noncomputable def capIso : Fin 6 → R3 ≃ₗᵢ[ℝ] R3 :=
  ![LinearIsometryEquiv.refl ℝ R3, flipL ![false, false, true], cycL, cycL.trans (flipL ![true, false, false]),
    cycL.trans cycL, (cycL.trans cycL).trans (flipL ![false, true, false])]

open Mix057 in
/-- **The icosahedron in the octahedron at the golden section** (Pacioli's position): each corner `v` of the icosahedron
`PIco` lies on the edge `AB` of the octahedron `POcta` between two corners `A`, `B` that are neither equal nor opposite,
with `φ² v = φ A + B` (so `v − A = (B − A)/φ²` and `v − B = (A − B)/φ`); the listed corners lie in the solids. -/
theorem icosa_golden_section :
    (∀ k : Fin 12, ∃ i j : Fin 6, i ≠ j ∧ POcta.sP i ≠ zvSmul (-1, 0) (POcta.sP j) ∧
      zvSmul (1, 1) (PIco.sP k) = zvAdd (zvSmul (0, 1) (POcta.sP i)) (POcta.sP j)) ∧
    (∀ k, toR3 (evV (PIco.sP k)) ∈ PIco.S) ∧ (∀ i, toR3 (evV (POcta.sP i)) ∈ POcta.S) := by
  exact FacePyr.icosa_golden_section

open Mix057 in
/-- **Table 2: an icosahedron and six Admiral Caps make the regular octahedron** (DICTO's Admiral Caps; the
icosahedron in the octahedron at the golden section, `icosa_golden_section`). The six Admiral Caps are the images
`capIso k '' cap` of the Admiral Cap `cap` at the corner `(0, 0, φ²/2)` under the identity, the sign change of `z`, the
cyclic permutation `cycL` (`(x, y, z) ↦ (z, x, y)`), it followed by the sign change of `x`, its square, and that followed
by the sign change of `y`: the caps at the corners `+z, −z, +x, −x, +y, −y`. The octahedron `octaL` is the union of the
icosahedron `icosa` and the six caps, with pairwise disjoint interiors, and its volume is the icosahedron's and six
caps'. -/
theorem admiral_caps :
    octaL = icosa ∪ ⋃ k, capIso k '' cap ∧
    (∀ k, Disjoint (interior icosa) (interior (capIso k '' cap))) ∧
    Pairwise (fun k k' => Disjoint (interior (capIso k '' cap)) (interior (capIso k' '' cap))) ∧
    (volume octaL).toReal = (volume icosa).toReal + 6 * (volume cap).toReal := by
  exact FacePyr.admiral_caps

end AristotlesPyramid
