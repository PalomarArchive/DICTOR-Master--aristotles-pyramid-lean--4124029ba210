module

public import DictoNesting.Aristotle44
public import DictoNesting.Vol.Mix057
public import DictoNesting.Extreme

@[expose] public section

/-!
# Record 052 (Aristotle's Pyramid): the shape of Antonius and the two densities of Table 2 in Lean

* `antonius_antiprism`: Antonius (`DictoNesting.Aristotle44.Antonius`, the golden rhombohedron less the Cleo-Icos at its two
  sharp corners: the six corners `vᵢ` and `vᵢ + vⱼ`) is a **trigonal antiprism**: the hull of its six listed corners,
  bounded by eight triangles (every face plane through exactly three corners, every corner on four faces); the two cut
  triangles (faces 0 and 6, corners `0, 1, 2` and `3, 4, 5`) lie in parallel planes on either side of the centre; the
  point reflection in the centre maps the corners onto themselves (so the top triangle is the bottom one turned through
  `60°` about the axis); and the rotation `R = R2 / 2` (orthogonal: `R2 R2ᵀ = 4 I`) permutes the corners, keeps each cut
  triangle and moves every corner: the axis is three-fold. (`antonius_eq`, `rhombo_eq` of `DictoNesting.Aristotle44`
  give the volumes.)
* `icosa_octet_density`: with `DictoNesting.Mix057.octa_decomp` (the octahedron of edge `φ²/√2` is the icosahedron of
  edge 1 and six Admiral Caps), the icosahedra of edge 1 in the octet's octahedra and of edge `1/2` in its tetrahedra
  (the tetrahedron of edge `L` = four face pyramids `Q′`) take `(175 − 75√5)/12` of the octet cell
  (one octahedron and two tetrahedra).
* `dodeca_cube_roofs`, `dogstar_cube_roofs`, `dodeca_dogstar_density`: the dodecahedron of edge 1 has the volume of the
  cube of edge `φ` and six of Euclid's roofs, the Dogstar the cube less six roofs (`Mix057.roofs_pairwise`,
  `Mix057.Roof*_sub`: the six roofs pointing in lie in the cube and meet pairwise in null sets), and the dodecahedra on
  alternate cubes take `(5 + √5)/8` of space (one dodecahedron per two cubes).

With Claude (Anthropic).
-/

namespace Grp51.R052

open Set MeasureTheory DehnCanon.Library DictoHeptahedraProof DictoNesting
open scoped Pointwise

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open DictoNesting.VolA44Antonius in
theorem ant_in : ∀ k, ∀ i, zpNonneg (zpSub (sB i) (zvDot (sA i) (sP k))) = true := by decide +kernel
open DictoNesting.VolA44Antonius in
theorem ant_sum : ∑ k, sP k = ((0, 0), (0, 0), (0, 0)) := by decide +kernel

def antTri : Fin 6 → Fin 8 × Fin 8 × Fin 8 := ![(0, 1, 2), (0, 1, 4), (0, 2, 5), (1, 3, 4), (4, 5, 6), (2, 3, 6)]
def antNeg : Fin 6 → Fin 6 := ![4, 5, 3, 2, 0, 1]
def antRot : Fin 6 → Fin 6 := ![2, 0, 1, 5, 3, 4]
/-- Twice the three-fold rotation of Antonius (rows). -/
def R2 : Fin 3 → ZV := ![((1, -1), (0, 1), (1, 0)), ((0, -1), (-1, 0), (-1, 1)), ((1, 0), (1, -1), (0, 1))]
def R2app (p : ZV) : ZV := (zvDot (R2 0) p, zvDot (R2 1) p, zvDot (R2 2) p)

open DictoNesting.VolA44Antonius in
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
  refine ⟨sol_eq_convexHull fan ant_in (by decide) ant_sum,
    extremePoints_sol fan ant_in (by decide) ant_sum antTri (by decide +kernel) (by decide +kernel), ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide⟩

lemma sqrt5_eq : Real.sqrt 5 = 2 * gold - 1 := by unfold gold; ring
lemma gold_pos' : 0 < gold := lt_trans one_pos one_lt_gold

/-- **The icosahedral octet** (DICTO's F21): per octet cell (one octahedron of edge `L = φ²/√2`, two tetrahedra of edge `L`,
each tetrahedron four face pyramids `Q′`) the icosahedra (one of edge 1, two of edge `1/2`) take `(175 − 75√5)/12`. -/
theorem icosa_octet_density :
    (volume Mix057.icosa).toReal * (1 + 2 * (1 / 2) ^ 3) /
      ((volume Mix057.octaL).toReal + 2 * (4 * (volume Mix057.pieceQ').toReal)) = (175 - 75 * Real.sqrt 5) / 12 := by
  have g := gold_pos'
  rw [Mix057.icosa_volume, Mix057.octaL_volume, Mix057.Q'_volume, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), sqrt5_eq,
    div_eq_iff (by positivity)]
  linear_combination ((-25 / 24 : ℝ) * gold ^ 2 + (25 / 24 : ℝ) * gold ^ 3 + (-25 / 12 : ℝ) * gold ^ 4 + (25 / 8 : ℝ) * gold ^ 5) * gold_sq

/-- The dodecahedron of edge 1 has the volume of the cube of edge `φ` and six of Euclid's roofs. -/
theorem dodeca_cube_roofs : (volume Mix057.dodeca).toReal = (volume Mix057.cubeφ).toReal + 6 * (volume Mix057.roof).toReal := by
  have g := gold_pos'
  rw [Mix057.dodeca_volume, Mix057.cube_volume, Mix057.roof_volume, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  linear_combination ((-1 / 1 : ℝ) * gold ^ 0 + (-1 / 1 : ℝ) * gold ^ 1) * gold_sq

/-- The Dogstar has the volume of the cube of edge `φ` less six roofs. -/
theorem dogstar_cube_roofs : (volume Mix057.dogstar).toReal = (volume Mix057.cubeφ).toReal - 6 * (volume Mix057.roof).toReal := by
  have g := gold_pos'
  rw [Mix057.dogstar_volume, Mix057.cube_volume, Mix057.roof_volume, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  linear_combination ((-1 / 1 : ℝ) * gold ^ 0 + (-1 / 1 : ℝ) * gold ^ 1) * gold_sq

/-- **Dodecahedra on alternate cubes take `(5 + √5)/8` of space** (one dodecahedron of edge 1 per two cubes of edge `φ`). -/
theorem dodeca_dogstar_density : (volume Mix057.dodeca).toReal / (2 * (volume Mix057.cubeφ).toReal) = (5 + Real.sqrt 5) / 8 := by
  have g := gold_pos'
  rw [Mix057.dodeca_volume, Mix057.cube_volume, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    sqrt5_eq, div_eq_iff (by positivity)]
  linear_combination ((-2 / 1 : ℝ) * gold ^ 0 + (-3 / 2 : ℝ) * gold ^ 1 + (-1 / 2 : ℝ) * gold ^ 2) * gold_sq

end Grp51.R052
