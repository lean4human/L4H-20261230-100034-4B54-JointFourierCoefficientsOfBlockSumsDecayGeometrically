import Mathlib
import Target
import LevProof.Pair

theorem Lev.bsum_swap_other {G : Type} [AddCommGroup G] {n r : ℕ}
    (B : Fin n → Fin (r + 1)) (σ : Fin n ≃ G) (p q : Fin n) (i : Fin (r + 1))
    (hp : B p ≠ i) (hq : B q ≠ i) :
    (∑ j : Fin n, if B j = i then ((Equiv.swap p q).trans σ) j else 0) =
      ∑ j : Fin n, if B j = i then σ j else 0 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : B j = i
  · have hjp : j ≠ p := fun h => hp (h ▸ hj)
    have hjq : j ≠ q := fun h => hq (h ▸ hj)
    simp [hj, Equiv.swap_apply_of_ne_of_ne hjp hjq]
  · simp [hj]

theorem Lev.bsum_swap_cross {G : Type} [AddCommGroup G] {n r : ℕ}
    (B : Fin n → Fin (r + 1)) (σ : Fin n ≃ G) (p q : Fin n) (i : Fin (r + 1))
    (hp : B p = i) (hq : B q ≠ i) :
    (∑ j : Fin n, if B j = i then ((Equiv.swap p q).trans σ) j else 0) + σ p =
      (∑ j : Fin n, if B j = i then σ j else 0) + σ q := by
  have hpt : ∀ j : Fin n, (if B j = i then ((Equiv.swap p q).trans σ) j else 0) =
      (if B j = i then σ j else 0) + (if j = p then σ q - σ p else 0) := by
    intro j
    by_cases hjp : j = p
    · subst hjp
      simp [hp]
    · by_cases hj : B j = i
      · have hjq : j ≠ q := fun h => hq (h ▸ hj)
        simp [hj, hjp, Equiv.swap_apply_of_ne_of_ne hjp hjq]
      · simp [hj, hjp]
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ p (fun _ => σ q - σ p)]
  simp only [Finset.mem_univ, ite_true]
  abel

theorem Lev.block_points {n r : ℕ} (B : Fin n → Fin (r + 1)) (i : Fin (r + 1)) (m : ℕ)
    (hm : m ≤ levBlockSize B i) :
    ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ k, B (f k) = i := by
  unfold levBlockSize at hm
  refine ⟨fun k => (Finset.univ.filter fun j => B j = i).orderEmbOfFin rfl (Fin.castLE hm k),
    ?_, ?_⟩
  · intro a b hab
    have h1 := ((Finset.univ.filter fun j => B j = i).orderEmbOfFin rfl).injective hab
    exact Fin.castLE_injective hm h1
  · intro k
    have hmem := Finset.orderEmbOfFin_mem (Finset.univ.filter fun j => B j = i) rfl
      (Fin.castLE hm k)
    exact (Finset.mem_filter.mp hmem).2

theorem Lev.coeff_bound (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (r : ℕ)
    (B : Fin (Fintype.card G) → Fin (r + 1)) (R : Fin (r + 1)) (χ : Fin (r + 1) → AddChar G ℂ)
    (hR : χ R = 1) (i0 : Fin (r + 1)) (hi0 : χ i0 ≠ 1) (m : ℕ)
    (hm : ∀ i, m ≤ levBlockSize B i) (hm8 : m ≤ Fintype.card G / 8) :
    ‖levFourierCoeff G B χ‖ ≤ ((3 : ℝ) / 4) ^ m := by
  have hne : i0 ≠ R := fun h => hi0 (h ▸ hR)
  obtain ⟨p, hpinj, hpB⟩ := Lev.block_points B i0 m (hm i0)
  obtain ⟨q, hqinj, hqB⟩ := Lev.block_points B R m (hm R)
  have h8 : 8 * m ≤ Fintype.card G := by omega
  have key := LevProof.twisted_sum_bound (P := Fin (Fintype.card G)) (G := G) (χ i0) hi0 p q
    (Finset.univ : Finset (Fin m))
    (by
      intro i _ j _ heq
      have h1 := congrArg B heq
      rw [hpB, hqB] at h1
      exact hne h1)
    (by
      intro i _ j _ hij heq
      exact hij (hpinj heq))
    (by
      intro i _ j _ hij heq
      exact hij (hqinj heq))
    (by simpa using h8)
    (fun σ => ∏ i : Fin (r + 1), χ i (∑ j : Fin (Fintype.card G), if B j = i then σ j else 0))
    (by
      intro σ
      rw [norm_prod]
      refine le_of_eq (Finset.prod_eq_one fun i _ => ?_)
      exact AddChar.norm_apply _ _)
    (by
      intro k _ σ
      rw [← Finset.mul_prod_erase Finset.univ
          (fun i : Fin (r + 1) => χ i (∑ j : Fin (Fintype.card G),
            if B j = i then ((Equiv.swap (p k) (q k)).trans σ) j else 0))
          (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ
          (fun i : Fin (r + 1) => χ i (∑ j : Fin (Fintype.card G), if B j = i then σ j else 0))
          (Finset.mem_univ i0)]
      have hrest : ∏ i ∈ (Finset.univ : Finset (Fin (r + 1))).erase i0,
            χ i (∑ j : Fin (Fintype.card G),
              if B j = i then ((Equiv.swap (p k) (q k)).trans σ) j else 0) =
          ∏ i ∈ (Finset.univ : Finset (Fin (r + 1))).erase i0,
            χ i (∑ j : Fin (Fintype.card G), if B j = i then σ j else 0) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hii0 : i ≠ i0 := Finset.ne_of_mem_erase hi
        by_cases hiR : i = R
        · rw [hiR, hR, AddChar.one_apply, AddChar.one_apply]
        · rw [Lev.bsum_swap_other B σ (p k) (q k) i (by rw [hpB]; exact fun h => hii0 h.symm)
            (by rw [hqB]; exact fun h => hiR h.symm)]
      have hcross := Lev.bsum_swap_cross B σ (p k) (q k) i0 (hpB k)
        (by rw [hqB]; exact fun h => hne h.symm)
      have hmain : χ i0 (∑ j : Fin (Fintype.card G),
            if B j = i0 then ((Equiv.swap (p k) (q k)).trans σ) j else 0) * χ i0 (σ (p k)) =
          χ i0 (∑ j : Fin (Fintype.card G), if B j = i0 then σ j else 0) * χ i0 (σ (q k)) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hcross]
      rw [hrest]
      linear_combination
        (∏ i ∈ (Finset.univ : Finset (Fin (r + 1))).erase i0,
          χ i (∑ j : Fin (Fintype.card G), if B j = i then σ j else 0)) * hmain)
  have hcard : Fintype.card (Fin (Fintype.card G) ≃ G) = Nat.factorial (Fintype.card G) := by
    rw [Fintype.card_equiv (Fintype.equivFin G).symm, Fintype.card_fin]
  have hpos : (0 : ℝ) < (Nat.factorial (Fintype.card G) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  unfold levFourierCoeff
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hpos]
  rw [hcard] at key
  simpa using key

theorem wishpool_solution : wishpool_target_prop := by
  intro G _ _ _ r B R χ _ _ _ hR hex m hm hm8
  obtain ⟨i0, hi0⟩ := hex
  exact Lev.coeff_bound G r B R χ hR i0 hi0 m hm hm8
