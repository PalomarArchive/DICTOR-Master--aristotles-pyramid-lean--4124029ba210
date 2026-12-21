module

public import DictoNesting.VolZ
public import DictoNesting.VolZ

@[expose] public section

/-!
# Exact volume: A44Cleo (roadmap L3.3)

Written by `scripts/vol_fan.py`: 4 faces, 4 corners, each face's corners in cyclic order (`fL`), each face edge's
neighbouring face (`fG`) and multiple (`fM / 128`); every condition of `ZFan` checked by the kernel (`fan`). The fan
determinants sum to `T = (128, 128)` in `ℤ[φ]`, so the volume is `T / 6` (≈ 55.851391760).

With Claude (Anthropic).
-/

namespace DictoNesting.VolA44Cleo

open DehnCanon.Library DictoHeptahedraProof DictoNesting MeasureTheory
open scoped Pointwise

def sA : Fin 4 → ZV := ![((16, 0), (-16, -16), (0, -16)), ((16, 0), (16, 16), (0, -16)), ((0, -32), (0, 0), (0, 0)), ((-32, 32), (0, 0), (0, 32))]
def sB : Fin 4 → ZP := ![(32, 32), (32, 32), (32, 32), (32, 32)]
def sP : Fin 4 → ZV := ![((0, -1), (0, 0), (-1, -2)), ((0, -1), (4, 0), (-1, 2)), ((0, -1), (-4, 0), (-1, 2)), ((0, 3), (0, 0), (3, -2))]
def fL : Fin 4 → List (Fin 4) := ![[2, 0, 3], [3, 0, 1], [1, 0, 2], [3, 1, 2]]
def fGL : Fin 4 → List (Fin 4) := ![[2, 1, 3], [0, 2, 3], [1, 0, 3], [1, 2, 0]]
def fML : Fin 4 → List ZP := ![[(2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1)], [(2, -1), (2, -1), (2, -1)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 128 where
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
    (128, 128) := by decide +kernel

/-- **The volume of A44Cleo is `(128, 128) / 6`** (`(a, b)` is `a + bφ`). -/
theorem volume_eq : volume (sol (nR sA) (bR sB)) = ENNReal.ofReal (ev (128, 128) / 6) := volume_sol_eq fan _ total

/-- The piece itself is this solid scaled by `1/4`: its volume is `(128, 128) / (6 · 4³)`. -/
theorem volume_unit : volume ((1 / 4 : ℝ) • sol (nR sA) (bR sB)) = ENNReal.ofReal (ev (128, 128) / (6 * 4 ^ 3)) := by
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, volume_eq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_pos (by norm_num)]
  field_simp

end DictoNesting.VolA44Cleo
