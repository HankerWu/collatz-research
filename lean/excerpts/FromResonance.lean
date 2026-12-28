import Synthesis.RebuildWord

namespace ResonanceExternal
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {ι : Type} {I : Finset ι} {k w : ι → ℕ} {μ : ℝ}

/-- Clear the rounding errors before identifying a common multiplier. -/
theorem cross (h : ∀ i ∈ I, ∀ j ∈ I, |(k i : ℝ) - μ * w i| * w j < 1/2)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) :
    k i * w j = k j * w i := by
  have bound : ∀ a ∈ I, ∀ b ∈ I, k a * w b ≤ k b * w a := by
    intro a ha b hb
    have f := h a ha b hb
    have g := h b hb a ha
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (w b)), ← abs_mul] at f
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (w a)), ← abs_mul] at g
    have H : ((k a * w b : ℕ) : ℝ) < ↑(k b * w a) + 1 := by
      push_cast
      linarith only [(abs_lt.mp f).2, (abs_lt.mp g).1]
    have hh : k a * w b < k b * w a + 1 := by exact_mod_cast H
    exact Nat.le_of_lt_succ hh
  exact le_antisymm (bound i hi j hj) (bound j hj i hi)

/-- Extremal rows are allowed to be different.  A clock maximum gives a
pure power of three and a count minimum gives a pure power of two. -/
theorem extract (d e : ι → ℕ) {a b : ι} (ha : a ∈ I) (hb : b ∈ I)
    (hda : d a = 0) (heb : e b = 0) (hk : 0 < k a)
    (h : ∀ i ∈ I, ∀ j ∈ I,
      |(k i : ℝ) - μ * ↑(2 ^ d i * 3 ^ e i : ℕ)| * ↑(2 ^ d j * 3 ^ e j : ℕ) < 1/2) :
    ∃ M : ℕ, 0 < M ∧ ∀ i ∈ I, k i = M * (2 ^ d i * 3 ^ e i) := by
  have pair := cross (w := fun i => 2 ^ d i * 3 ^ e i) h ha hb
  simp only [hda,heb,pow_zero,mul_one,one_mul] at pair
  have hd : 3 ^ e a ∣ k a * 2 ^ d b := by rw [pair]; exact dvd_mul_left _ _
  have hc : Nat.Coprime (3 ^ e a) (2 ^ d b) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)
  obtain ⟨M,hM⟩ := hc.dvd_of_dvd_mul_right hd
  refine ⟨M,Nat.pos_of_ne_zero (fun he => ?_),?_⟩
  · rw [hM,he,mul_zero] at hk
    omega
  intro i hi
  have hi' := cross (w := fun i => 2 ^ d i * 3 ^ e i) h ha hi
  simp only [hda,pow_zero,one_mul,hM] at hi'
  apply Nat.mul_left_cancel (show 0 < 3 ^ e a by positivity)
  rw [← mul_assoc,hi',mul_comm]

variable {X S : Finset ℕ} {A B : ℕ → ι → ℝ} {r : ℝ}

/-- Sum a two-coordinate Gram matrix on all ordered pairs, including
the diagonal. A lower bound on one coordinate suffices on S. -/
theorem squares (hs : S ⊆ X) (hr : 0 ≤ r)
    (good : ∀ x ∈ S, ∀ i ∈ I, r ≤ A x i) (B : ℕ → ι → ℝ) :
    S.card * ((I.card : ℝ) * r)^2 ≤
      ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ X, (A x i * A x j + B x i * B x j) := by
  let f := fun x => (∑ i ∈ I, A x i)^2 + (∑ i ∈ I, B x i)^2
  calc
    _ = ∑ _x ∈ S, ((I.card : ℝ) * r)^2 := by simp
    _ ≤ ∑ x ∈ S, f x := by
      apply sum_le_sum
      intro x hx
      have H : I.card * r ≤ ∑ i ∈ I, A x i := by
        simpa using (sum_le_sum (s := I) (f := fun _ => r) (g := A x) (good x hx))
      exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) H 2) (sq_nonneg _)
    _ ≤ ∑ x ∈ X, f x :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by
      simp only [f,sq,sum_mul_sum,← sum_add_distrib]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm

/-- One nonzero frequency difference works for the whole sample.
All points outside the chosen aligned set are unrestricted. -/
theorem select (hi : 1 < I.card) (hs : S ⊆ X) (hr : 0 ≤ r)
    (good : ∀ x ∈ S, ∀ i ∈ I, r ≤ A x i)
    (unit : ∀ x ∈ X, ∀ i ∈ I, A x i * A x i + B x i * B x i = 1) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧
      S.card * (I.card * r)^2 ≤ (I.card : ℝ) *
        (X.card + (I.card - (1:ℝ)) * ∑ x ∈ X, (A x i * A x j + B x i * B x j)) := by
  let C := fun i j => ∑ x ∈ X, (A x i * A x j + B x i * B x j)
  have ip : 0 < I.card := by omega
  obtain ⟨i, hii, him⟩ := exists_max_image I (fun u => ∑ j ∈ I, C u j)
    (card_pos.mp ip)
  have hcard : (I.erase i).card + 1 = I.card := card_erase_add_one hii
  obtain ⟨j, hjj, hjm⟩ := exists_max_image (I.erase i) (C i) (card_pos.mp (by omega))
  refine ⟨i,hii,j,(mem_erase.mp hjj).2,(mem_erase.mp hjj).1.symm,?_⟩
  have diag : C i i = X.card := by
    unfold C
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun x hx => unit x hx i hii)]
    simp
  have ce : ((I.erase i).card : ℝ) = I.card - (1:ℝ) := by
    have he : ((I.erase i).card : ℝ) + 1 = I.card := by exact_mod_cast hcard
    linarith
  apply (squares hs hr good B).trans
  calc
    _ ≤ ∑ _u ∈ I, ∑ v ∈ I, C i v := sum_le_sum him
    _ = (I.card : ℝ) * (C i i + ∑ v ∈ I.erase i, C i v) := by
      rw [add_sum_erase _ _ hii]
      simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [diag]
      exact add_le_add_right (by simpa [ce] using
        (sum_le_sum (s := I.erase i) (f := C i) (g := fun _ => C i j) hjm)) _


#check cross
#check extract
#check squares
#check select

#print axioms cross
#print axioms extract
#print axioms squares
#print axioms select

end
end ResonanceExternal
