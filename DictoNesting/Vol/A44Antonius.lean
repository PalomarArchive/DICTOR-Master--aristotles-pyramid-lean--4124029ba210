module

public import DictoNesting.VolZ
public import DictoNesting.VolZ

@[expose] public section

/-!
# Exact volume: A44Antonius (roadmap L3.3)

Written by `scripts/vol_fan.py`: 8 faces, 6 corners, each face's corners in cyclic order (`fL`), each face edge's
neighbouring face (`fG`) and multiple (`fM / 16`); every condition of `ZFan` checked by the kernel (`fan`). The fan
determinants sum to `T = (64, 64)` in `ℤ[φ]`, so the volume is `T / 6` (≈ 27.925695880).

With Claude (Anthropic).
-/

namespace DictoNesting.VolA44Antonius

open DehnCanon.Library DictoHeptahedraProof DictoNesting MeasureTheory
open scoped Pointwise

def sA : Fin 8 → ZV := ![((8, -8), (0, 0), (0, -8)), ((0, -8), (0, 0), (0, 0)), ((4, 0), (4, 4), (0, -4)), ((-4, 0), (4, 4), (0, 4)), ((-4, 0), (-4, -4), (0, 4)), ((4, 0), (-4, -4), (0, -4)), ((-8, 8), (0, 0), (0, 8)), ((0, 8), (0, 0), (0, 0))]
def sB : Fin 8 → ZP := ![(8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8)]
def sP : Fin 6 → ZV := ![((0, -1), (2, 0), (-1, 0)), ((0, -1), (-2, 0), (-1, 0)), ((0, 1), (0, 0), (1, -2)), ((0, -1), (0, 0), (-1, 2)), ((0, 1), (-2, 0), (1, 0)), ((0, 1), (2, 0), (1, 0))]
def fL : Fin 8 → List (Fin 6) := ![[1, 0, 2], [3, 0, 1], [2, 0, 5], [5, 0, 3], [3, 1, 4], [4, 1, 2], [5, 3, 4], [4, 2, 5]]
def fGL : Fin 8 → List (Fin 8) := ![[1, 2, 5], [3, 0, 4], [0, 3, 7], [2, 1, 6], [1, 5, 6], [4, 0, 7], [3, 4, 7], [5, 2, 6]]
def fML : Fin 8 → List ZP := ![[(2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1)]]
def fG (j : Fin 8) (k : ℕ) : Fin 8 := (fGL j).getD k 0
def fM (j : Fin 8) (k : ℕ) : ZP := (fML j).getD k (0, 0)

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
    (64, 64) := by decide +kernel

/-- **The volume of A44Antonius is `(64, 64) / 6`** (`(a, b)` is `a + bφ`). -/
theorem volume_eq : volume (sol (nR sA) (bR sB)) = ENNReal.ofReal (ev (64, 64) / 6) := volume_sol_eq fan _ total

/-- The piece itself is this solid scaled by `1/2`: its volume is `(64, 64) / (6 · 2³)`. -/
theorem volume_unit : volume ((1 / 2 : ℝ) • sol (nR sA) (bR sB)) = ENNReal.ofReal (ev (64, 64) / (6 * 2 ^ 3)) := by
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, volume_eq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_pos (by norm_num)]
  field_simp

end DictoNesting.VolA44Antonius
