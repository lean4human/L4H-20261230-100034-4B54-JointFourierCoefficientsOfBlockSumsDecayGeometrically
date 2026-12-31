import Mathlib

open scoped BigOperators

namespace LevProof

variable {P G : Type} [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G]

theorem sum_perm_comp {M : Type} [AddCommMonoid M] (ρ : Equiv.Perm P) (F : (P ≃ G) → M) :
    ∑ σ : P ≃ G, F (ρ.trans σ) = ∑ σ : P ≃ G, F σ := by
  let e : (P ≃ G) ≃ (P ≃ G) :=
    { toFun := fun σ => ρ.trans σ
      invFun := fun σ => ρ.symm.trans σ
      left_inv := fun σ => by ext x; simp
      right_inv := fun σ => by ext x; simp }
  exact Equiv.sum_comp e F

theorem char_ne_zero [AddCommGroup G] (χ : AddChar G ℂ) (a : G) : χ a ≠ 0 := by
  have h : ‖χ a‖ = 1 := AddChar.norm_apply χ a
  intro h0
  rw [h0, norm_zero] at h
  exact zero_ne_one h

theorem swap_sym_bound [AddCommGroup G] (χ : AddChar G ℂ) {ι : Type} [DecidableEq ι]
    (p q : ι → P) (I : Finset ι) :
    (∀ i ∈ I, ∀ j ∈ I, p i ≠ q j) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ p j) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → q i ≠ q j) →
    ∀ F : (P ≃ G) → ℂ,
      (∀ i ∈ I, ∀ σ : P ≃ G,
        F ((Equiv.swap (p i) (q i)).trans σ) * χ (σ (p i)) = F σ * χ (σ (q i))) →
      ‖∑ σ : P ≃ G, F σ‖ ≤
        ∑ σ : P ≃ G, ‖F σ‖ * ∏ i ∈ I, (‖χ (σ (p i)) + χ (σ (q i))‖ / 2) := by
  induction I using Finset.induction_on with
  | empty =>
    intro _ _ _ F _
    simp only [Finset.prod_empty, mul_one]
    exact norm_sum_le _ _
  | insert i0 I hi0 ih =>
    intro hpq hp hq F hF
    have hmem : ∀ i ∈ I, i ∈ insert i0 I := fun i hi => Finset.mem_insert_of_mem hi
    have h0 : i0 ∈ insert i0 I := Finset.mem_insert_self _ _
    have hne : ∀ i ∈ I, i ≠ i0 := fun i hi h => hi0 (h ▸ hi)
    let F' : (P ≃ G) → ℂ := fun σ =>
      F σ * ((χ (σ (p i0)) + χ (σ (q i0))) / 2 * (χ (σ (p i0)))⁻¹)
    have hsum : ∑ σ : P ≃ G, F σ = ∑ σ : P ≃ G, F' σ := by
      have h1 : ∑ σ : P ≃ G, F σ = ∑ σ : P ≃ G, F σ * χ (σ (q i0)) * (χ (σ (p i0)))⁻¹ := by
        rw [← sum_perm_comp (Equiv.swap (p i0) (q i0)) F]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← hF i0 h0 σ, mul_assoc, mul_inv_cancel₀ (char_ne_zero χ _), mul_one]
      have h2 : ∑ σ : P ≃ G, F' σ =
          (∑ σ : P ≃ G, F σ + ∑ σ : P ≃ G, F σ * χ (σ (q i0)) * (χ (σ (p i0)))⁻¹) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have := char_ne_zero χ (σ (p i0))
        simp only [F']
        field_simp
      rw [h2, ← h1]
      ring
    have hF' : ∀ i ∈ I, ∀ σ : P ≃ G,
        F' ((Equiv.swap (p i) (q i)).trans σ) * χ (σ (p i)) = F' σ * χ (σ (q i)) := by
      intro i hi σ
      have e1 : Equiv.swap (p i) (q i) (p i0) = p i0 :=
        Equiv.swap_apply_of_ne_of_ne (hp i0 h0 i (hmem i hi) (hne i hi).symm)
          (hpq i0 h0 i (hmem i hi))
      have e2 : Equiv.swap (p i) (q i) (q i0) = q i0 :=
        Equiv.swap_apply_of_ne_of_ne (hpq i (hmem i hi) i0 h0).symm
          (hq i0 h0 i (hmem i hi) (hne i hi).symm)
      simp only [F', Equiv.trans_apply, e1, e2]
      have := hF i (hmem i hi) σ
      calc F ((Equiv.swap (p i) (q i)).trans σ) *
            ((χ (σ (p i0)) + χ (σ (q i0))) / 2 * (χ (σ (p i0)))⁻¹) * χ (σ (p i))
          = (F ((Equiv.swap (p i) (q i)).trans σ) * χ (σ (p i))) *
            ((χ (σ (p i0)) + χ (σ (q i0))) / 2 * (χ (σ (p i0)))⁻¹) := by ring
        _ = F σ * ((χ (σ (p i0)) + χ (σ (q i0))) / 2 * (χ (σ (p i0)))⁻¹) * χ (σ (q i)) := by
            rw [this]; ring
    have key := ih (fun i hi j hj => hpq i (hmem i hi) j (hmem j hj))
      (fun i hi j hj => hp i (hmem i hi) j (hmem j hj))
      (fun i hi j hj => hq i (hmem i hi) j (hmem j hj)) F' hF'
    rw [hsum]
    refine key.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_insert hi0]
    simp only [F', norm_mul, norm_div, norm_inv, AddChar.norm_apply χ]
    simp
    ring

end LevProof
