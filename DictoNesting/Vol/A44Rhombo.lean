module

public import DictoNesting.VolZ
public import DictoNesting.VolZ

@[expose] public section

/-!
# Exact volume: A44Rhombo (roadmap L3.3)

Written by `scripts/vol_fan.py`: 6 faces, 8 corners, each face's corners in cyclic order (`fL`), each face edge's
neighbouring face (`fG`) and multiple (`fM / 16`); every condition of `ZFan` checked by the kernel (`fan`). The fan
determinants sum to `T = (96, 96)` in `ℤ[φ]`, so the volume is `T / 6` (≈ 41.888543820).

With Claude (Anthropic).
-/

namespace DictoNesting.VolA44Rhombo

open DehnCanon.Library DictoHeptahedraProof DictoNesting MeasureTheory
open scoped Pointwise

def sA : Fin 6 → ZV := ![((4, 0), (-4, -4), (0, -4)), ((4, 0), (4, 4), (0, -4)), ((0, 8), (0, 0), (0, 0)), ((0, -8), (0, 0), (0, 0)), ((-4, 0), (-4, -4), (0, 4)), ((-4, 0), (4, 4), (0, 4))]
def sB : Fin 6 → ZP := ![(8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8)]
def sP : Fin 8 → ZV := ![((0, -1), (0, 0), (-1, -2)), ((0, -1), (2, 0), (-1, 0)), ((0, -1), (-2, 0), (-1, 0)), ((0, 1), (0, 0), (1, -2)), ((0, -1), (0, 0), (-1, 2)), ((0, 1), (-2, 0), (1, 0)), ((0, 1), (2, 0), (1, 0)), ((0, 1), (0, 0), (1, 2))]
def fL : Fin 6 → List (Fin 8) := ![[2, 0, 3, 5], [3, 0, 1, 6], [5, 3, 6, 7], [1, 0, 2, 4], [4, 2, 5, 7], [6, 1, 4, 7]]
def fGL : Fin 6 → List (Fin 6) := ![[3, 1, 2, 4], [0, 3, 5, 2], [0, 1, 5, 4], [1, 0, 4, 5], [3, 0, 2, 5], [1, 3, 4, 2]]
def fML : Fin 6 → List ZP := ![[(2, -1), (2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1), (2, -1)]]
def fG (j : Fin 6) (k : ℕ) : Fin 6 := (fGL j).getD k 0
def fM (j : Fin 6) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 16 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (96, 96) := by decide +kernel

/-- **The volume of A44Rhombo is `(96, 96) / 6`** (`(a, b)` is `a + bφ`). -/
theorem volume_eq : volume (sol (nR sA) (bR sB)) = ENNReal.ofReal (ev (96, 96) / 6) := volume_sol_eq fan _ total

/-- The piece itself is this solid scaled by `1/2`: its volume is `(96, 96) / (6 · 2³)`. -/
theorem volume_unit : volume ((1 / 2 : ℝ) • sol (nR sA) (bR sB)) = ENNReal.ofReal (ev (96, 96) / (6 * 2 ^ 3)) := by
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, volume_eq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_pos (by norm_num)]
  field_simp

end DictoNesting.VolA44Rhombo
