import Mathlib

namespace MersenneChen

set_option exponentiation.threshold 2204 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The Mersenne and Wagstaff numbers cannot both be prime for prime exponents in this interval. -/
theorem upperBoundThrough2203 {p : ℕ} (hp : p.Prime) (hBound : p ≤ 2203)
    (hMersenne : (2 ^ p - 1).Prime) (hWagstaff : ((2 ^ p + 1) / 3).Prime) : p ≤ 127 := by
  by_contra hLarge
  have lower : 128 ≤ p := by omega
  have test := lucas_lehmer_necessity p (by omega) hMersenne
  have f521 : 501203 ∣ (2 ^ (521 : ℕ) + 1) / 3 := by decide +kernel
  have f607 : 115331 ∣ (2 ^ (607 : ℕ) + 1) / 3 := by decide +kernel
  have f1279 : 706009 ∣ (2 ^ (1279 : ℕ) + 1) / 3 := by decide +kernel
  have f2203 : 13219 ∣ (2 ^ (2203 : ℕ) + 1) / 3 := by decide +kernel
  interval_cases p <;>
    first
    | (norm_num at hp; done)
    | (norm_num at test; done)
    | (rcases hWagstaff.eq_one_or_self_of_dvd _ f521 with h | h <;> norm_num at h)
    | (rcases hWagstaff.eq_one_or_self_of_dvd _ f607 with h | h <;> norm_num at h)
    | (rcases hWagstaff.eq_one_or_self_of_dvd _ f1279 with h | h <;> norm_num at h)
    | (rcases hWagstaff.eq_one_or_self_of_dvd _ f2203 with h | h <;> norm_num at h)
private theorem pow_four_eq_one_of_divisor {r p : ℕ}
    (hd : r ∣ 2 ^ p - 1 ∨ r ∣ 2 ^ p + 1) : (4 : ZMod r) ^ p = 1 := by
  have hTwo : (2 : ZMod r) ^ p = 1 ∨ (2 : ZMod r) ^ p = -1 := by
    rcases hd with hd | hd
    · left
      have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have hPos : 1 ≤ (2 : ℕ) ^ p := pow_pos (by decide : 0 < (2 : ℕ)) _
      rw [Nat.cast_sub hPos] at h
      push_cast at h
      exact sub_eq_zero.mp h
    · right
      have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      push_cast at h
      exact eq_neg_of_add_eq_zero_left h
  calc
    (4 : ZMod r) ^ p = ((2 : ZMod r) ^ 2) ^ p := by norm_num
    _ = ((2 : ZMod r) ^ p) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 p]
    _ = 1 := by rcases hTwo with h | h <;> simp [h]

/-- Any fixed divisor greater than three can eliminate at most one prime exponent,
across both the Mersenne and the Wagstaff numbers. -/
theorem primeExponentUnique {r p q : ℕ} (hr : 3 < r) (hp : p.Prime) (hq : q.Prime)
    (h₁ : r ∣ 2 ^ p - 1 ∨ r ∣ (2 ^ p + 1) / 3)
    (h₂ : r ∣ 2 ^ q - 1 ∨ r ∣ (2 ^ q + 1) / 3)
    (hpThree : 3 ∣ 2 ^ p + 1) (hqThree : 3 ∣ 2 ^ q + 1) : p = q := by
  have lift {k : ℕ} (hThree : 3 ∣ 2 ^ k + 1)
      (h : r ∣ 2 ^ k - 1 ∨ r ∣ (2 ^ k + 1) / 3) : (4 : ZMod r) ^ k = 1 := by
    apply pow_four_eq_one_of_divisor
    refine h.imp id ?_
    intro hd
    rw [← Nat.div_mul_cancel hThree]
    exact dvd_mul_of_dvd_left hd _
  have hOrder : orderOf (4 : ZMod r) ≠ 1 := by
    intro h
    have hFour : (4 : ZMod r) = 1 := by simpa [h] using pow_orderOf_eq_one (4 : ZMod r)
    have hThree : (↑(3 : ℕ) : ZMod r) = 0 := by
      have hIdentity : (↑(3 : ℕ) : ZMod r) = 4 - 1 := by norm_num
      exact hIdentity.trans (sub_eq_zero.mpr hFour)
    have hDvd := (ZMod.natCast_eq_zero_iff _ _).mp hThree
    exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) hDvd)
  have hP := (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one (lift hpThree h₁))
  have hQ := (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one (lift hqThree h₂))
  exact (hP.resolve_left hOrder).symm.trans (hQ.resolve_left hOrder)

end MersenneChen

#print axioms MersenneChen.primeExponentUnique
#print axioms MersenneChen.upperBoundThrough2203
