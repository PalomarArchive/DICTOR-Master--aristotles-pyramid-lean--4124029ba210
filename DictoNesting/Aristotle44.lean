module

public import DictoNesting.Vol.A44Cleo
public import DictoNesting.Vol.A44Rhombo
public import DictoNesting.Vol.A44Antonius

@[expose] public section

/-!
# The volumes in Aristotle's Pyramid (paper #44; roadmap L3)

For the icosahedron with corners `(0, ±1, ±φ)` (cyclic; edge 2) and one face `v₁ = (0, 1, φ)`, `v₂ = (0, −1, φ)`,
`v₃ = (φ, 0, 1)`: the Cleo-Icos is the cone from the centre over that face, the golden rhombohedron is spanned by
`v₁, v₂, v₃` (its sharp corner at the centre), and Antonius is the rhombohedron less the Cleo-Icos at its two sharp corners,
the solid with the six corners `vᵢ` and `vᵢ + vⱼ`. Each is given here as the solid of its exact face planes, centred and
scaled by an integer (`vol_fan.py`); from the kernel-checked fan certificates:

* `cleo_volume`: `(3 + √5)/6`; `rhombo_volume`: `3 + √5`; `antonius_volume`: `2(3 + √5)/3`;
* **`antonius_eq`: Antonius has exactly 4 times the Cleo-Icos's volume, `rhombo_eq`: the rhombohedron 6 times** (§ on
  the Cleo-Icos and Antonius filling space two to one).

With Claude (Anthropic). DICTO's roadmap, 11 Dec 2026.
-/

namespace DictoNesting.Aristotle44

open MeasureTheory DehnCanon.Library DictoHeptahedraProof DictoNesting
open scoped Pointwise

noncomputable def Cleo : Set R3 := (1 / 4 : ℝ) • sol (nR VolA44Cleo.sA) (bR VolA44Cleo.sB)
noncomputable def Rhombo : Set R3 := (1 / 2 : ℝ) • sol (nR VolA44Rhombo.sA) (bR VolA44Rhombo.sB)
noncomputable def Antonius : Set R3 := (1 / 2 : ℝ) • sol (nR VolA44Antonius.sA) (bR VolA44Antonius.sB)

theorem cleo_volume : volume Cleo = ENNReal.ofReal ((3 + √5) / 6) := by
  rw [Cleo, VolA44Cleo.volume_unit]; congr 1; simp only [ev, gold]; push_cast; ring

theorem rhombo_volume : volume Rhombo = ENNReal.ofReal (3 + √5) := by
  rw [Rhombo, VolA44Rhombo.volume_unit]; congr 1; simp only [ev, gold]; push_cast; ring

theorem antonius_volume : volume Antonius = ENNReal.ofReal (2 * (3 + √5) / 3) := by
  rw [Antonius, VolA44Antonius.volume_unit]; congr 1; simp only [ev, gold]; push_cast; ring

/-- **Antonius has exactly four times the volume of the Cleo-Icos.** -/
theorem antonius_eq : volume Antonius = 4 * volume Cleo := by
  rw [antonius_volume, cleo_volume, show (4 : ENNReal) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- **The golden rhombohedron has exactly six times the volume of the Cleo-Icos.** -/
theorem rhombo_eq : volume Rhombo = 6 * volume Cleo := by
  rw [rhombo_volume, cleo_volume, show (6 : ENNReal) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

end DictoNesting.Aristotle44
