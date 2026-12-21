module

public import Mathlib
public import DictoHeptahedra.ZPhi

@[expose] public section

/-!
# Nesting and touching of solids with corners in `ℤ[φ]` (roadmap L1, step a)

A solid is given by face planes `a i · x ≤ b i` (`faceSolid`) or by its corners (`cornerSolid`, the convex hull).
`insideB` checks exactly, in `ℤ[φ]`, that every corner of one solid satisfies every face inequality of another;
`cornerSolid_subset_faceSolid` proves that the whole hull then lies inside. `onFaceB` checks that a corner lies on a
face plane; `touch` proves the contact. All checks are Boolean functions on `ℤ × ℤ` pairs, evaluated by Lean's kernel
(`decide +kernel`), with `ev_nonneg` (exact positivity through the norm) as the bridge to the reals.

With Claude (Anthropic). DICTO's roadmap, 10 Dec 2026.
-/

namespace DictoNesting

open DictoHeptahedraProof Set

variable {m n : ℕ}

/-- The solid cut out by the face planes `a i · x ≤ b i`. -/
def faceSolid (a : Fin m → ZV) (b : Fin m → ZP) : Set (Fin 3 → ℝ) :=
  {x | ∀ i, fLin (a i) x ≤ ev (b i)}

/-- The convex hull of the corners `p j`. -/
def cornerSolid (p : Fin n → ZV) : Set (Fin 3 → ℝ) :=
  convexHull ℝ (range fun j => evV (p j))

lemma convex_faceSolid (a : Fin m → ZV) (b : Fin m → ZP) : Convex ℝ (faceSolid a b) := by
  have : faceSolid a b = ⋂ i, {x | fLin (a i) x ≤ ev (b i)} := by ext x; simp [faceSolid]
  rw [this]
  exact convex_iInter fun i => convex_halfSpace_le (fLin (a i)).isLinear _

/-- Exact check: every corner `p j` satisfies every face inequality `a i · p j ≤ b i`. -/
def insideB (a : Fin m → ZV) (b : Fin m → ZP) (p : Fin n → ZV) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => zpNonneg (zpSub (b i) (zvDot (a i) (p j)))

theorem corner_mem_faceSolid {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV}
    (h : insideB a b p = true) (j : Fin n) : evV (p j) ∈ faceSolid a b := by
  intro i
  simp only [insideB, List.all_eq_true, List.mem_finRange, forall_const] at h
  have hn := ev_nonneg (h i j)
  rw [ev_sub] at hn
  rw [fLin_evV]
  linarith

/-- **Nesting.** If every corner of `p` satisfies every face inequality of `(a, b)`, the hull of `p` lies inside. -/
theorem cornerSolid_subset_faceSolid {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV}
    (h : insideB a b p = true) : cornerSolid p ⊆ faceSolid a b :=
  convexHull_min (by rintro _ ⟨j, rfl⟩; exact corner_mem_faceSolid h j) (convex_faceSolid a b)

/-- Exact check: corner `p j` lies on face plane `i`. -/
def onFaceB (a : Fin m → ZV) (b : Fin m → ZP) (p : Fin n → ZV) (i : Fin m) (j : Fin n) : Bool :=
  decide (zvDot (a i) (p j) = b i)

/-- **Touching.** A corner on a face plane is a point of the hull lying on that plane. -/
theorem touch {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV} {i : Fin m} {j : Fin n}
    (h : onFaceB a b p i j = true) :
    evV (p j) ∈ cornerSolid p ∧ fLin (a i) (evV (p j)) = ev (b i) := by
  refine ⟨subset_convexHull ℝ _ ⟨j, rfl⟩, ?_⟩
  simp only [onFaceB, decide_eq_true_eq] at h
  rw [fLin_evV, h]

/-- The number of (face, corner) contacts. -/
def contactCount (a : Fin m → ZV) (b : Fin m → ZP) (p : Fin n → ZV) : ℕ :=
  ((List.finRange m).flatMap fun i => (List.finRange n).filter fun j => onFaceB a b p i j).length

end DictoNesting
