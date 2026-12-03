import FormalConjectures.ErdosProblems.«358»

/-! Sylvester's correspondence. The length of an interval and the sum of its
endpoints are the two factors of twice the represented number. This adapts
the previous proof by @Rolandjg. -/

open Finset Erdos358

theorem OMA.solution : type_of% @Erdos358.f_id := by
  funext n
  rw [f, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
    exact (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k + 2, 1))
      (by simp [Function.Injective]) (by simp [intervalRepresentations])).ncard
  have S (u k : ℕ) : 2 * ∑ i ∈ Icc u (u + k), id i = (k + 1) * (2 * u + k) := by
    induction k
    · simp
    · rw [← add_assoc, sum_Icc_succ_top (by omega), id]
      nlinarith
  refine (Set.ncard_congr (fun d _ => (n / d - d / 2 + (d / 2 + 1 - n / d), n / d + d / 2))
    ?_ ?_ ?_).symm
  · intro d hd
    simp [Nat.odd_iff] at hd
    obtain ⟨⟨⟨q, rfl⟩, hq⟩, ho⟩ := hd
    simp at hq
    rw [Nat.mul_div_cancel_left _ (by omega)]
    set u := q - d / 2 + (d / 2 + 1 - q)
    set v := q + d / 2
    refine ⟨by omega, by omega, ?_⟩
    have hs := S u (v - u)
    rw [Nat.add_sub_of_le (by omega),
      show v - u + 1 = min d (2 * q) by omega,
      show 2 * u + (v - u) = max d (2 * q) by omega,
      min_mul_max] at hs
    nlinarith
  · intro d e hd he h
    simp [Nat.odd_iff] at hd he h
    omega
  · rintro ⟨u, v⟩ ⟨hu, -, hs⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le
      (show u ≤ v by by_contra h; simp_all [Icc_eq_empty h])
    have := hs ▸ S u k
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · obtain rfl : n = (2 * j + 1) * (u + j) := by linarith
      exact ⟨2 * j + 1, by simp; omega, by simp; omega⟩
    · obtain rfl : n = (2 * (u + j) + 1) * (j + 1) := by linarith
      exact ⟨2 * (u + j) + 1, by simp, by simp; omega⟩
