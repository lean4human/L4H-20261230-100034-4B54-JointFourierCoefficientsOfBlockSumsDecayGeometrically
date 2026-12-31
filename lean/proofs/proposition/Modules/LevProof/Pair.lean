import Mathlib
import LevProof.Swap

open scoped BigOperators

namespace LevProof

variable {P G : Type} [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G]

theorem char_sum_compl_bound [AddCommGroup G] (χ : AddChar G ℂ) (hχ : χ ≠ 1) (σ : P ≃ G)
    (Q : Finset P) :
    ‖∑ a ∈ Q, χ (σ a)‖ ≤ (Fintype.card P : ℝ) - Q.card := by
  have hsum : ∑ a : P, χ (σ a) = 0 := by
    rw [Equiv.sum_comp σ (fun g => χ g)]
    exact AddChar.sum_eq_zero_of_ne_one hχ
  have hsplit : ∑ a ∈ Q, χ (σ a) + ∑ a ∈ Qᶜ, χ (σ a) = 0 := by
    rw [Finset.sum_add_sum_compl, hsum]
  have hneg : ∑ a ∈ Q, χ (σ a) = -∑ a ∈ Qᶜ, χ (σ a) := eq_neg_of_add_eq_zero_left hsplit
  rw [hneg, norm_neg]
  calc ‖∑ a ∈ Qᶜ, χ (σ a)‖ ≤ ∑ a ∈ Qᶜ, ‖χ (σ a)‖ := norm_sum_le _ _
    _ = (Qᶜ.card : ℝ) := by simp [AddChar.norm_apply]
    _ = (Fintype.card P : ℝ) - Q.card := by
        rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ Q)]

theorem pair_char_bound [AddCommGroup G] (χ : AddChar G ℂ) (hχ : χ ≠ 1) (σ : P ≃ G)
    (Q : Finset P) (hQ : 3 * Fintype.card P ≤ 4 * Q.card) :
    ∑ x ∈ Q.offDiag, ‖χ (σ x.1) + χ (σ x.2)‖ / 2 ≤
      (3 / 4 : ℝ) * ((Q.card : ℝ) * ((Q.card : ℝ) - 1)) := by
  have hMn : 3 * (Fintype.card P : ℝ) ≤ 4 * (Q.card : ℝ) := by exact_mod_cast hQ
  have hcs := char_sum_compl_bound χ hχ σ Q
  have hS0 : 0 ≤ ‖∑ a ∈ Q, χ (σ a)‖ := norm_nonneg _
  have hM0 : (0 : ℝ) ≤ (Q.card : ℝ) := Nat.cast_nonneg _
  have hsq : ∀ x : P × P, ‖χ (σ x.1) + χ (σ x.2)‖ ^ 2 =
      2 + 2 * (χ (σ x.1) * (starRingEnd ℂ) (χ (σ x.2))).re := by
    intro x
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, AddChar.norm_apply, AddChar.norm_apply]
    ring
  have hprod : ∑ x ∈ Q ×ˢ Q, (χ (σ x.1) * (starRingEnd ℂ) (χ (σ x.2))) =
      (∑ a ∈ Q, χ (σ a)) * (starRingEnd ℂ) (∑ a ∈ Q, χ (σ a)) := by
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_product]
  have hdiag : ∑ x ∈ Q.diag, (χ (σ x.1) * (starRingEnd ℂ) (χ (σ x.2))) = ((Q.card : ℝ) : ℂ) := by
    rw [Finset.sum_diag]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
  have hsplit : ∑ x ∈ Q.offDiag, (χ (σ x.1) * (starRingEnd ℂ) (χ (σ x.2))) =
      (∑ a ∈ Q, χ (σ a)) * (starRingEnd ℂ) (∑ a ∈ Q, χ (σ a)) - ((Q.card : ℝ) : ℂ) := by
    rw [← hprod, ← hdiag, ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag Q)]
    ring
  have hre : ∑ x ∈ Q.offDiag, (χ (σ x.1) * (starRingEnd ℂ) (χ (σ x.2))).re =
      ‖∑ a ∈ Q, χ (σ a)‖ ^ 2 - (Q.card : ℝ) := by
    rw [← Complex.re_sum, hsplit, Complex.sub_re, Complex.mul_conj, Complex.ofReal_re,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hD : (Q.offDiag.card : ℝ) = (Q.card : ℝ) * ((Q.card : ℝ) - 1) := by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  have hsumsq : ∑ x ∈ Q.offDiag, ‖χ (σ x.1) + χ (σ x.2)‖ ^ 2 =
      2 * ((Q.card : ℝ) * ((Q.card : ℝ) - 1)) + 2 * (‖∑ a ∈ Q, χ (σ a)‖ ^ 2 - (Q.card : ℝ)) := by
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hre, nsmul_eq_mul, hD]
    ring
  have hcsz := sq_sum_le_card_mul_sum_sq (s := Q.offDiag)
    (f := fun x : P × P => ‖χ (σ x.1) + χ (σ x.2)‖)
  rw [hsumsq, hD] at hcsz
  have hX : ∑ x ∈ Q.offDiag, ‖χ (σ x.1) + χ (σ x.2)‖ / 2 =
      (∑ x ∈ Q.offDiag, ‖χ (σ x.1) + χ (σ x.2)‖) / 2 := by
    rw [Finset.sum_div]
  rw [hX]
  set X : ℝ := ∑ x ∈ Q.offDiag, ‖χ (σ x.1) + χ (σ x.2)‖ with hXdef
  set M : ℝ := (Q.card : ℝ) with hM
  set s : ℝ := ‖∑ a ∈ Q, χ (σ a)‖ with hs
  have hDnn : 0 ≤ M * (M - 1) := by
    rw [← hD]; exact Nat.cast_nonneg _
  have hs3 : s ≤ M / 3 := by linarith
  have hs2 : s ^ 2 ≤ (M / 3) ^ 2 := pow_le_pow_left₀ hS0 hs3 2
  have hgoal : (X / 2) ^ 2 ≤ ((3 / 4 : ℝ) * (M * (M - 1))) ^ 2 := by
    have h1 : X ^ 2 ≤ M * (M - 1) * (2 * (M * (M - 1)) + 2 * ((M / 3) ^ 2 - M)) := by
      refine hcsz.trans (mul_le_mul_of_nonneg_left ?_ hDnn)
      linarith
    have h2 : 2 * (M * (M - 1)) + 2 * ((M / 3) ^ 2 - M) ≤ (9 / 4 : ℝ) * (M * (M - 1)) := by
      nlinarith [mul_nonneg hM0 hM0]
    have h3 := mul_le_mul_of_nonneg_left h2 hDnn
    nlinarith [h1, h3]
  exact (abs_le_of_sq_le_sq' hgoal (by positivity)).2

theorem pair_avg_bound [AddCommGroup G] (χ : AddChar G ℂ) (hχ : χ ≠ 1) {ι : Type}
    [DecidableEq ι] (p q : ι → P) (I : Finset ι) :
    (∀ i ∈ I, ∀ j ∈ I, p i ≠ q j) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ p j) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → q i ≠ q j) →
    8 * I.card ≤ Fintype.card P →
    ∑ σ : P ≃ G, ∏ i ∈ I, (‖χ (σ (p i)) + χ (σ (q i))‖ / 2) ≤
      (3 / 4 : ℝ) ^ I.card * (Fintype.card (P ≃ G) : ℝ) := by
  induction I using Finset.induction_on with
  | empty =>
    intro _ _ _ _
    simp
  | insert i0 I hi0 ih =>
    intro hpq hp hq hcard
    have hmem : ∀ i ∈ I, i ∈ insert i0 I := fun i hi => Finset.mem_insert_of_mem hi
    have h0 : i0 ∈ insert i0 I := Finset.mem_insert_self _ _
    have hne : ∀ i ∈ I, i ≠ i0 := fun i hi h => hi0 (h ▸ hi)
    rw [Finset.card_insert_of_notMem hi0] at hcard ⊢
    have ihb := ih (fun i hi j hj => hpq i (hmem i hi) j (hmem j hj))
      (fun i hi j hj => hp i (hmem i hi) j (hmem j hj))
      (fun i hi j hj => hq i (hmem i hi) j (hmem j hj)) (by omega)
    set H : (P ≃ G) → ℝ := fun σ => ∏ i ∈ I, (‖χ (σ (p i)) + χ (σ (q i))‖ / 2) with hH
    have hHnn : ∀ σ, 0 ≤ H σ := fun σ => Finset.prod_nonneg fun i _ => by positivity
    set Q : Finset P := Finset.univ \ (I.image p ∪ I.image q) with hQ
    have hQmem : ∀ a : P, a ∈ Q ↔ (∀ i ∈ I, p i ≠ a) ∧ (∀ i ∈ I, q i ≠ a) := by
      intro a
      simp only [hQ, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, not_or, not_exists, not_and]
    have hp0Q : p i0 ∈ Q := (hQmem _).2
      ⟨fun i hi => hp i (hmem i hi) i0 h0 (hne i hi), fun i hi => (hpq i0 h0 i (hmem i hi)).symm⟩
    have hq0Q : q i0 ∈ Q := (hQmem _).2
      ⟨fun i hi => hpq i (hmem i hi) i0 h0, fun i hi => hq i (hmem i hi) i0 h0 (hne i hi)⟩
    have hQcard : Fintype.card P ≤ Q.card + 2 * I.card := by
      have h1 : (I.image p ∪ I.image q).card ≤ 2 * I.card := by
        calc (I.image p ∪ I.image q).card ≤ (I.image p).card + (I.image q).card :=
              Finset.card_union_le _ _
          _ ≤ I.card + I.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * I.card := by ring
      have h2 := Finset.le_card_sdiff (I.image p ∪ I.image q) (Finset.univ : Finset P)
      rw [Finset.card_univ, ← hQ] at h2
      omega
    have hpair : ∀ x ∈ Q.offDiag,
        ∑ σ : P ≃ G, (‖χ (σ (p i0)) + χ (σ (q i0))‖ / 2) * H σ =
          ∑ σ : P ≃ G, (‖χ (σ x.1) + χ (σ x.2)‖ / 2) * H σ := by
      intro x hx
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hx
      have hpq0 : p i0 ≠ q i0 := hpq i0 h0 i0 h0
      have hac : x.1 ≠ Equiv.swap (p i0) x.1 (q i0) := by
        intro h
        have h' : Equiv.swap (p i0) x.1 (p i0) = Equiv.swap (p i0) x.1 (q i0) := by
          rw [Equiv.swap_apply_left]; exact h
        exact hpq0 ((Equiv.swap (p i0) x.1).injective h')
      have hcQ : Equiv.swap (p i0) x.1 (q i0) ∈ Q := by
        rw [Equiv.swap_apply_def]
        split_ifs
        · exact ha
        · exact hp0Q
        · exact hq0Q
      let ρ : Equiv.Perm P := Equiv.swap (Equiv.swap (p i0) x.1 (q i0)) x.2 * Equiv.swap (p i0) x.1
      have hρp : ρ (p i0) = x.1 := by
        simp only [ρ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hac hab
      have hρq : ρ (q i0) = x.2 := by
        simp only [ρ, Equiv.Perm.mul_apply]
        exact Equiv.swap_apply_left _ _
      have hρfix : ∀ y, y ∉ Q → ρ y = y := by
        intro y hy
        have n1 : y ≠ p i0 := fun h => hy (h ▸ hp0Q)
        have n2 : y ≠ x.1 := fun h => hy (h ▸ ha)
        have n3 : y ≠ Equiv.swap (p i0) x.1 (q i0) := fun h => hy (h ▸ hcQ)
        have n4 : y ≠ x.2 := fun h => hy (h ▸ hb)
        simp only [ρ, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne n1 n2, Equiv.swap_apply_of_ne_of_ne n3 n4]
      have hpiQ : ∀ i ∈ I, p i ∉ Q := fun i hi h => ((hQmem _).1 h).1 i hi rfl
      have hqiQ : ∀ i ∈ I, q i ∉ Q := fun i hi h => ((hQmem _).1 h).2 i hi rfl
      rw [← sum_perm_comp ρ]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hHρ : H (ρ.trans σ) = H σ := by
        simp only [hH, Equiv.trans_apply]
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [hρfix _ (hpiQ i hi), hρfix _ (hqiQ i hi)]
      rw [hHρ]
      simp only [Equiv.trans_apply, hρp, hρq]
    have hD : (Q.offDiag.card : ℝ) = (Q.card : ℝ) * ((Q.card : ℝ) - 1) := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
      ring
    have hQ6 : 6 ≤ Q.card := by omega
    have hDpos : 0 < (Q.card : ℝ) * ((Q.card : ℝ) - 1) := by
      have h6 : (6 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hQ6
      nlinarith
    have hQ34 : 3 * Fintype.card P ≤ 4 * Q.card := by omega
    have htotal : (Q.card : ℝ) * ((Q.card : ℝ) - 1) *
        ∑ σ : P ≃ G, (‖χ (σ (p i0)) + χ (σ (q i0))‖ / 2) * H σ ≤
        (Q.card : ℝ) * ((Q.card : ℝ) - 1) * ((3 / 4 : ℝ) * ∑ σ : P ≃ G, H σ) := by
      calc (Q.card : ℝ) * ((Q.card : ℝ) - 1) *
            ∑ σ : P ≃ G, (‖χ (σ (p i0)) + χ (σ (q i0))‖ / 2) * H σ
          = ∑ x ∈ Q.offDiag, ∑ σ : P ≃ G, (‖χ (σ (p i0)) + χ (σ (q i0))‖ / 2) * H σ := by
            rw [Finset.sum_const, nsmul_eq_mul, hD]
        _ = ∑ x ∈ Q.offDiag, ∑ σ : P ≃ G, (‖χ (σ x.1) + χ (σ x.2)‖ / 2) * H σ :=
            Finset.sum_congr rfl hpair
        _ = ∑ σ : P ≃ G, (∑ x ∈ Q.offDiag, ‖χ (σ x.1) + χ (σ x.2)‖ / 2) * H σ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_mul]
        _ ≤ ∑ σ : P ≃ G, ((3 / 4 : ℝ) * ((Q.card : ℝ) * ((Q.card : ℝ) - 1))) * H σ :=
            Finset.sum_le_sum fun σ _ =>
              mul_le_mul_of_nonneg_right (pair_char_bound χ hχ σ Q hQ34) (hHnn σ)
        _ = (Q.card : ℝ) * ((Q.card : ℝ) - 1) * ((3 / 4 : ℝ) * ∑ σ : P ≃ G, H σ) := by
            rw [← Finset.mul_sum]
            ring
    have hstep := le_of_mul_le_mul_left htotal hDpos
    calc ∑ σ : P ≃ G, ∏ i ∈ insert i0 I, (‖χ (σ (p i)) + χ (σ (q i))‖ / 2)
        = ∑ σ : P ≃ G, (‖χ (σ (p i0)) + χ (σ (q i0))‖ / 2) * H σ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_insert hi0]
      _ ≤ (3 / 4 : ℝ) * ∑ σ : P ≃ G, H σ := hstep
      _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ I.card * (Fintype.card (P ≃ G) : ℝ)) :=
          mul_le_mul_of_nonneg_left ihb (by norm_num)
      _ = (3 / 4 : ℝ) ^ (I.card + 1) * (Fintype.card (P ≃ G) : ℝ) := by
          rw [pow_succ]
          ring

theorem twisted_sum_bound [AddCommGroup G] (χ : AddChar G ℂ) (hχ : χ ≠ 1) {ι : Type}
    [DecidableEq ι] (p q : ι → P) (I : Finset ι)
    (hpq : ∀ i ∈ I, ∀ j ∈ I, p i ≠ q j)
    (hp : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ p j)
    (hq : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → q i ≠ q j)
    (hcard : 8 * I.card ≤ Fintype.card P)
    (F : (P ≃ G) → ℂ) (hF : ∀ σ, ‖F σ‖ ≤ 1)
    (htw : ∀ i ∈ I, ∀ σ : P ≃ G,
      F ((Equiv.swap (p i) (q i)).trans σ) * χ (σ (p i)) = F σ * χ (σ (q i))) :
    ‖∑ σ : P ≃ G, F σ‖ ≤ (3 / 4 : ℝ) ^ I.card * (Fintype.card (P ≃ G) : ℝ) := by
  refine (swap_sym_bound χ p q I hpq hp hq F htw).trans ?_
  refine le_trans ?_ (pair_avg_bound χ hχ p q I hpq hp hq hcard)
  refine Finset.sum_le_sum fun σ _ => ?_
  have hnn : 0 ≤ ∏ i ∈ I, (‖χ (σ (p i)) + χ (σ (q i))‖ / 2) :=
    Finset.prod_nonneg fun i _ => by positivity
  calc ‖F σ‖ * ∏ i ∈ I, (‖χ (σ (p i)) + χ (σ (q i))‖ / 2)
      ≤ 1 * ∏ i ∈ I, (‖χ (σ (p i)) + χ (σ (q i))‖ / 2) :=
        mul_le_mul_of_nonneg_right (hF σ) hnn
    _ = ∏ i ∈ I, (‖χ (σ (p i)) + χ (σ (q i))‖ / 2) := one_mul _

end LevProof
