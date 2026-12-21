module

public import DictoNesting.Hull
public import DictoNesting.HullTight
public import DehnCanon.Dehn5Edges

@[expose] public section

/-!
# From the exact data of a station to its Dehn invariant (roadmap L2.1)

A solid with corners and face planes in `ℤ[φ]` (`DictoNesting`), proved to be both the hull of its corners and the solid
of its planes (`faceSolid a b = cornerSolid p`), is carried into Euclidean space `R3` of the Dehn library (`DehnCanon`).
Finite checks on the data, evaluated by Lean's kernel, give the library's edge certificate `IsEdgeData`, and so its Dehn
invariant as the sum over the edges of length ⊗ dihedral angle (`IsEdgeData.dehnSet_eq`). The one fact about points,
`cover`, comes from `mem_convexHull_tight` applied to the two faces of a pair and a count of the corners they share.

With Claude (Anthropic). DICTO's roadmap, 11 Dec 2026.
-/

namespace DictoNesting

open DictoHeptahedraProof Set DehnCanon.Library
open scoped RealInnerProductSpace

/-- `Fin 3 → ℝ` into Euclidean space. -/
noncomputable def toR3 : (Fin 3 → ℝ) →ₗ[ℝ] R3 := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap

lemma inner_toR3 (u x : Fin 3 → ℝ) : ⟪toR3 u, toR3 x⟫ = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 := by
  simp [toR3, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]

lemma inner_toR3_evV (f : ZV) (x : Fin 3 → ℝ) : ⟪toR3 (evV f), toR3 x⟫ = fLin f x := by
  rw [inner_toR3]; simp [fLin, evV]

variable {m n e : ℕ}

/-- The data in Euclidean space. -/
noncomputable def nR (a : Fin m → ZV) : Fin m → R3 := fun i => toR3 (evV (a i))
noncomputable def bR (b : Fin m → ZP) : Fin m → ℝ := fun i => ev (b i)
noncomputable def pR (p : Fin n → ZV) : Fin n → R3 := fun k => toR3 (evV (p k))

lemma toR3_surj (y : R3) : ∃ x, toR3 x = y := ⟨(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) y, by simp [toR3]⟩

lemma mem_sol_iff (a : Fin m → ZV) (b : Fin m → ZP) (x : Fin 3 → ℝ) :
    toR3 x ∈ sol (nR a) (bR b) ↔ x ∈ faceSolid a b := by
  simp only [sol, faceSolid, mem_setOf_eq, nR, bR, inner_toR3_evV]

/-- **The finite checks** (all on `ℤ[φ]` pairs): corners inside, a triple of faces at each corner (certificate `t`), the two
faces of each edge different, different edges on different face pairs, the edge's corners on its two faces, every other
face strictly below one of them, and for every pair of faces the corners on both: none, one, or exactly the two corners of
an edge with that pair. -/
def edgeChecks (a : Fin m → ZV) (b : Fin m → ZP) (p : Fin n → ZV) (fi fj : Fin e → Fin m) (vk vl : Fin e → Fin n)
    (t : Fin n → Fin m × Fin m × Fin m) : Bool :=
  let on := fun (i : Fin m) (k : Fin n) => decide (zvDot (a i) (p k) = b i)
  let below := fun (i : Fin m) (k : Fin n) => zpPos (zpSub (b i) (zvDot (a i) (p k)))
  insideB a b p &&
  (List.finRange n).all (fun k => let (m₁, m₂, m₃) := t k
    decide (m₁ ≠ m₂) && decide (m₁ ≠ m₃) && decide (m₂ ≠ m₃) && on m₁ k && on m₂ k && on m₃ k) &&
  (List.finRange e).all (fun x => decide (fi x ≠ fj x) && on (fi x) (vk x) && on (fi x) (vl x) && on (fj x) (vk x) &&
    on (fj x) (vl x) && decide (vk x ≠ vl x)) &&
  (List.finRange e).all (fun x => (List.finRange e).all (fun y =>
    decide (x = y) || !(decide (fi x = fi y) && decide (fj x = fj y) || decide (fi x = fj y) && decide (fj x = fi y)))) &&
  (List.finRange e).all (fun x => (List.finRange m).all (fun i =>
    decide (i = fi x) || decide (i = fj x) || below i (vk x) || below i (vl x))) &&
  (List.finRange m).all (fun i => (List.finRange m).all (fun j => decide (i = j) ||
    let common := (List.finRange n).filter (fun k => on i k && on j k)
    decide (common.length ≤ 1) ||
      (List.finRange e).any (fun x => (decide (fi x = i) && decide (fj x = j) || decide (fi x = j) && decide (fj x = i)) &&
        common.all (fun k => decide (k = vk x) || decide (k = vl x)))))

/-- A corner inside a face's half-space that lies on its plane in the reals lies on it exactly. -/
lemma on_of_real {f u : ZV} {c : ZP} (hin : zpNonneg (zpSub c (zvDot f u)) = true) (hr : fLin f (evV u) = ev c) :
    zvDot f u = c := by
  rw [fLin_evV] at hr
  simp only [zpNonneg, Bool.or_eq_true, decide_eq_true_eq] at hin
  rcases hin with h0 | hp
  · simp only [zpSub, Prod.mk.injEq] at h0
    exact Prod.ext (by linarith [h0.1]) (by linarith [h0.2])
  · have := ev_pos hp; rw [ev_sub] at this; linarith

lemma inner_nR_pR (a : Fin m → ZV) (p : Fin n → ZV) (i : Fin m) (k : Fin n) :
    ⟪nR a i, pR p k⟫ = ev (zvDot (a i) (p k)) := by
  rw [nR, pR, inner_toR3_evV, fLin_evV]

lemma eq_of_mem_len_le_one {α : Type*} {l : List α} (h : l.length ≤ 1) {x y : α} (hx : x ∈ l) (hy : y ∈ l) : x = y := by
  match l, h, hx, hy with
  | [], _, hx, _ => simp at hx
  | [_], _, hx, hy => simp at hx hy; rw [hx, hy]
  | _ :: _ :: _, h, _, _ => simp at h

/-- **The edge certificate from the data.** -/
theorem isEdgeData_of_checks (a : Fin m → ZV) (b : Fin m → ZP) (p : Fin n → ZV) (fi fj : Fin e → Fin m)
    (vk vl : Fin e → Fin n) (t : Fin n → Fin m × Fin m × Fin m) (h2 : faceSolid a b = cornerSolid p)
    (h : edgeChecks a b p fi fj vk vl t = true) : IsEdgeData (nR a) (bR b) (pR p) fi fj vk vl := by
  classical
  simp only [edgeChecks, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at h
  obtain ⟨⟨⟨⟨⟨hin, ht⟩, he⟩, hinj⟩, hoth⟩, hpair⟩ := h
  have hin' := hin
  simp only [insideB, List.all_eq_true, List.mem_finRange, forall_const] at hin'
  have onR : ∀ i k, decide (zvDot (a i) (p k) = b i) = true → ⟪nR a i, pR p k⟫ = bR b i := by
    intro i k hk; simp only [decide_eq_true_eq] at hk; rw [inner_nR_pR, hk]; rfl
  -- points of the solid are images of points of the hull
  have hsol : ∀ y ∈ sol (nR a) (bR b), ∃ x ∈ cornerSolid p, toR3 x = y := by
    intro y hy; obtain ⟨x, rfl⟩ := toR3_surj y
    exact ⟨x, h2 ▸ (mem_sol_iff a b x).1 hy, rfl⟩
  refine ⟨?bounded, ?corner_mem, ?corner_three, ?faces_ne, ?faces_inj, ?tight, ?other, ?cover⟩
  case bounded =>
    have hK0 : IsCompact (cornerSolid p) := by unfold cornerSolid; exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range _)
    have hc : Continuous (toR3 : (Fin 3 → ℝ) → R3) := by unfold toR3; fun_prop
    have hK : IsCompact (toR3 '' cornerSolid p) := hK0.image hc
    exact hK.isBounded.subset fun y hy => by obtain ⟨x, hx, rfl⟩ := hsol y hy; exact ⟨x, hx, rfl⟩
  case corner_mem =>
    intro k; exact (mem_sol_iff a b _).2 (corner_mem_faceSolid hin k)
  case corner_three =>
    intro k
    have := ht k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨⟨h12, h13⟩, h23⟩, o1⟩, o2⟩, o3⟩ := this
    exact ⟨(t k).1, (t k).2.1, (t k).2.2, h12, h13, h23, onR _ _ (by simpa using o1), onR _ _ (by simpa using o2),
      onR _ _ (by simpa using o3)⟩
  case faces_ne =>
    intro x; have := he x; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.1.1.1
  case faces_inj =>
    intro x y hxy
    by_contra hne
    have := hinj x y
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_true] at this
    rcases Set.pair_eq_pair_iff.1 hxy with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · rcases this with h | h
      · exact hne h
      · simp_all
    · rcases this with h | h
      · exact hne h
      · simp_all
  case tight =>
    intro x; obtain ⟨⟨⟨⟨⟨_, o1⟩, o2⟩, o3⟩, o4⟩, _⟩ := he x
    exact ⟨onR _ _ o1, onR _ _ o2, onR _ _ o3, onR _ _ o4⟩
  case other =>
    intro x i hi hj
    have := hoth x i
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with ((h | h) | h) | h
    · exact absurd h hi
    · exact absurd h hj
    · left; have := ev_pos h; rw [ev_sub] at this; rw [inner_nR_pR, bR]; linarith
    · right; have := ev_pos h; rw [ev_sub] at this; rw [inner_nR_pR, bR]; linarith
  case cover =>
    intro y hy i j hij hi hj
    obtain ⟨x, hx, rfl⟩ := hsol y hy
    have hiR : fLin (a i) x = ev (b i) := by rw [← inner_toR3_evV]; exact hi
    have hjR : fLin (a j) x = ev (b j) := by rw [← inner_toR3_evV]; exact hj
    have hle : ∀ (l : Fin m) (k : Fin n), fLin (a l) (evV (p k)) ≤ ev (b l) := by
      intro l k; have := ev_nonneg (hin' l k); rw [ev_sub] at this; rw [fLin_evV]; linarith
    -- first plane
    have hx1 := mem_convexHull_tight (fun k => evV (p k)) (fLin (a i)) (ev (b i)) (hle i) hx hiR
    -- second plane, on the corners of the first
    let Ti := {k : Fin n // fLin (a i) (evV (p k)) = ev (b i)}
    have hrange : range (fun k : Ti => evV (p k.1)) = (fun k => evV (p k)) '' {k | fLin (a i) (evV (p k)) = ev (b i)} := by
      ext z; constructor
      · rintro ⟨k, rfl⟩; exact ⟨k.1, k.2, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
    rw [← hrange] at hx1
    have hx2 := mem_convexHull_tight (fun k : Ti => evV (p k.1)) (fLin (a j)) (ev (b j)) (fun k => hle j k.1) hx1 hjR
    -- the corners on both planes are exactly on both, in Z[phi]
    have hS : ∀ k : Ti, fLin (a j) (evV (p k.1)) = ev (b j) →
        decide (zvDot (a i) (p k.1) = b i) = true ∧ decide (zvDot (a j) (p k.1) = b j) = true := by
      intro k hk
      exact ⟨by simpa using on_of_real (hin' i k.1) k.2, by simpa using on_of_real (hin' j k.1) hk⟩
    -- the common corners, as the list of the check
    set C := (List.finRange n).filter (fun k => decide (zvDot (a i) (p k) = b i) && decide (zvDot (a j) (p k) = b j)) with hC
    have hmemC : ∀ k : Ti, fLin (a j) (evV (p k.1)) = ev (b j) → k.1 ∈ C := by
      intro k hk; obtain ⟨h1, h2'⟩ := hS k hk
      simp only [hC, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]; exact ⟨h1, h2'⟩
    have hp := hpair i j
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, List.all_eq_true] at hp
    rcases hp with hp | hp | ⟨xe, hfaces, hcov⟩
    · exact absurd hp hij
    · -- at most one common corner: the point is that corner
      right
      have hsub : ∀ k : Ti, fLin (a j) (evV (p k.1)) = ev (b j) → ∀ k' : Ti, fLin (a j) (evV (p k'.1)) = ev (b j) → k.1 = k'.1 := by
        intro k hk k' hk'
        exact eq_of_mem_len_le_one hp (hmemC k hk) (hmemC k' hk')
      by_cases hne : ∃ k : Ti, fLin (a j) (evV (p k.1)) = ev (b j)
      · obtain ⟨k0, hk0⟩ := hne
        refine ⟨k0.1, ?_⟩
        have : (fun k : Ti => evV (p k.1)) '' {k | fLin (a j) (evV (p k.1)) = ev (b j)} ⊆ {evV (p k0.1)} := by
          rintro _ ⟨k, hk, rfl⟩; simp [hsub k hk k0 hk0]
        have hx3 := convexHull_mono this hx2
        rw [convexHull_singleton] at hx3
        rw [mem_singleton_iff.1 hx3]; rfl
      · push Not at hne
        have : (fun k : Ti => evV (p k.1)) '' {k | fLin (a j) (evV (p k.1)) = ev (b j)} = ∅ := by
          ext z; simp only [mem_image, mem_setOf_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
          intro k hk; exact absurd hk (hne k)
        rw [this, convexHull_empty] at hx2; exact absurd hx2 (notMem_empty _)
    · -- the two corners of an edge: the point is on its segment
      left
      refine ⟨xe, ?_, ?_⟩
      · rcases hfaces with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · rw [h1, h2']
        · rw [h1, h2', Set.pair_comm]
      · have : (fun k : Ti => evV (p k.1)) '' {k | fLin (a j) (evV (p k.1)) = ev (b j)} ⊆
            {evV (p (vk xe)), evV (p (vl xe))} := by
          rintro _ ⟨k, hk, rfl⟩
          have := hcov k.1 (hmemC k hk)
          rcases this with h | h <;> simp [h]
        have hx3 := convexHull_mono this hx2
        rw [convexHull_pair] at hx3
        obtain ⟨s1, s2, hs1, hs2, hs12, hxs⟩ := hx3
        exact ⟨s1, s2, hs1, hs2, hs12, by rw [← hxs, map_add, map_smul, map_smul]; rfl⟩

end DictoNesting
