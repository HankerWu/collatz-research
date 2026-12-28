import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RotorExternal

open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000

variable {G I J K L : Type} [AddCommGroup G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Count indices, allowing multiple paths at one residue. -/
def hist (a : I → G) (b : J → G) (r : G) : ℕ :=
  ∑ i, ∑ j, if a i - b j = r then 1 else 0

def mixed (a : I → G) (b : J → G) (c : K → G) (d : L → G) (s : G) : ℕ :=
  ∑ r, hist a b r * hist c d (r-s)

def energy (a : I → G) : ℕ := mixed a a a a 0

theorem expand (a : I → G) (b : J → G) (c : K → G) (d : L → G) (s : G) :
    mixed a b c d s =
      ∑ i, ∑ j, ∑ k, ∑ l, if a i - b j - (c k - d l) = s then 1 else 0 := by
  unfold mixed hist
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_eq_single (a i - b j)]
  · simp only [ite_true, one_mul]
    rw [show c k - d l = a i - b j - s ↔ a i - b j - (c k - d l) = s by
      constructor
      · intro h; rw [h]; abel
      · intro h; rw [← h]; abel]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem exchange (a : I → G) (b : J → G) :
    mixed a b a b 0 = mixed a a b b 0 := by
  rw [expand,expand]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  rw [show a i - b j - (a k - b l) = a i - a k - (b j - b l) by abel]

theorem pair (a : I → G) (b : J → G) (c : K → G) (d : L → G) (s : G) :
    mixed a b c d s ^ 2 ≤ mixed a a b b 0 * mixed c c d d 0 := by
  have shift : (∑ r, hist c d (r-s)^2) = ∑ r, hist c d r^2 :=
    Equiv.sum_comp (Equiv.subRight s) (fun r => hist c d r ^ 2)
  rw [← exchange,← exchange c d]
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset G) (hist a b) (fun r => hist c d (r-s))
  rw [shift] at h
  simpa only [mixed,sub_zero,sq] using h

/-- A carry changes the shift but never costs an extra constant. -/
theorem four (a : I → G) (b : J → G) (c : K → G) (d : L → G) (s : G) :
    mixed a b c d s ^ 4 ≤ energy a * energy b * (energy c * energy d) := by
  rw [show 4 = 2*2 from rfl, pow_mul]
  refine (Nat.pow_le_pow_left (pair a b c d s) 2).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul (pair a a b b 0) (pair c c d d 0)

/-- An integer upper certificate for each of four fibres. -/
theorem bound (a : I → G) (b : J → G) (c : K → G) (d : L → G) (s : G)
    {q A B C D : ℕ} (ha : q^4 * energy a ≤ A^4) (hb : q^4 * energy b ≤ B^4)
    (hc : q^4 * energy c ≤ C^4) (hd : q^4 * energy d ≤ D^4) :
    q^4 * mixed a b c d s ≤ A * B * (C * D) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [mul_pow,mul_pow (A*B),mul_pow A,mul_pow C]
  refine (Nat.mul_le_mul_left _ (four a b c d s)).trans ?_
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hc hd))

variable {H : Type} [AddCommGroup H] [Fintype H] {T : H → Type} [∀ r, Fintype (T r)]

/-- Group the original (possibly repeated) indices by a quotient.
    No uniqueness of the underlying paths is required. -/
theorem split (π : G →+ H) (f : ∀ r, T r → G)
    (project : ∀ r i, π (f r i) = r) {q : ℕ} (W : H → ℕ)
    (hw : ∀ r, q^4 * energy (f r) ≤ W r ^ 4) :
    q^4 * energy (fun p : Sigma T => f p.1 p.2) ≤
      ∑ a, ∑ b, ∑ c, ∑ d, if a - b - (c - d) = 0 then
        W a * W b * (W c * W d) else 0 := by
  rw [energy, expand]
  simp only [Fintype.sum_sigma]
  simp only [mul_sum]
  apply sum_le_sum
  intro a _
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_le_sum
  intro c _
  conv_lhs => arg 2; ext; arg 2; ext; rw [sum_comm]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  split_ifs with e
  · have h := bound (f a) (f b) (f c) (f d) 0 (hw a) (hw b) (hw c) (hw d)
    rw [expand] at h
    simpa only [mul_sum] using h
  · have ne (i : T a) (j : T b) (k : T c) (l : T d) :
        f a i - f b j - (f c k - f d l) ≠ 0 := by
      intro h
      apply e
      simpa only [map_sub,project,map_zero] using congrArg π h
    simp [ne]

#check hist
#check mixed
#check energy
#check expand
#check exchange
#check pair
#check four
#check bound
#check split

#print axioms hist
#print axioms mixed
#print axioms energy
#print axioms expand
#print axioms exchange
#print axioms pair
#print axioms four
#print axioms bound
#print axioms split

end
end RotorExternal

namespace StreamExternal
open RotorExternal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

variable {G H I J : Type} [AddCommGroup G] [Fintype G]
  [AddCommGroup H] [Fintype H] [Fintype I] [Fintype J]

/-- A continuation condition B d t typically bounds *every* terminal
    fibre by d^4 E ≤ t^4, including multiple visits to the same state. -/
def Charge (B : ℕ → ℕ → Prop) (q : ℕ) (f : I → G) (a : ℕ) : Prop :=
  ∀ d t, B d t → (q*d)^4 * energy f ≤ (a*t)^4

variable {B C : ℕ → ℕ → Prop} {q a : ℕ} {f : I → G}

theorem terminal (q : ℕ) (h : ∀ d t, B d t → d^4 * energy f ≤ t^4) :
    Charge B q f q := by
  intro d t ht
  rw [mul_pow,mul_assoc,mul_pow q t]
  exact Nat.mul_le_mul_left _ (h d t ht)

theorem vacant [IsEmpty I] (B : ℕ → ℕ → Prop) (q : ℕ) (f : I → G) :
    Charge B q f 0 := by
  intro d t _
  simp [energy, expand]

theorem affine (u : G →+ H) (hu : Function.Injective u) (c : H)
    (h : Charge B q f a) : Charge B q (fun i => c + u (f i)) a := by
  intro d t hd
  have he : energy (fun i => c + u (f i)) = energy f := by
    have kill (x : G) : u x = 0 ↔ x = 0 :=
      ⟨fun hx => hu (hx.trans (map_zero u).symm), fun hx => by rw [hx, map_zero]⟩
    simp only [energy, expand, add_sub_add_left_eq_sub, ← map_sub, kill]
  rw [he]
  exact h d t hd

theorem relabel (e : J ≃ I) (h : Charge B q f a) :
    Charge B q (fun j => f (e j)) a := by
  intro d t hd
  have he : energy (fun j => f (e j)) = energy f := by
    have step (r : G) : hist (fun j => f (e j)) (fun j => f (e j)) r = hist f f r := by
      unfold hist
      rw [← Equiv.sum_comp e (fun i : I => ∑ j : I, if f i - f j = r then 1 else (0 : ℕ))]
      apply sum_congr rfl
      intro i _
      exact Equiv.sum_comp e (fun j : I => if f (e i) - f j = r then 1 else (0 : ℕ))
    simp only [energy, mixed, step]
  rw [he]
  exact h d t hd

/-- Costs under a quotient are recombined without charging for the
    number of terminal states or the number of carries. -/
theorem merge {T : H → Type} [∀ r, Fintype (T r)]
    (π : G →+ H) (g : ∀ r, T r → G)
    (proj : ∀ r i, π (g r i) = r) (w : H → ℕ)
    (paid : ∀ r, Charge B q (g r) (w r))
    (cap : (∑ i, ∑ j, ∑ k, ∑ l, if i-j-(k-l) = 0 then
      w i * w j * (w k * w l) else 0) ≤ a^4) :
    Charge B q (fun p : Sigma T => g p.1 p.2) a := by
  intro d t hd
  refine (RotorExternal.split π g proj (fun i => w i * t)
    (fun i => paid i d t hd)).trans ?_
  rw [mul_pow a t]
  refine le_trans ?_ (Nat.mul_le_mul_right (t^4) cap)
  simp only [sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
  split_ifs <;> exact le_of_eq (by ring)

/-- Insert an entire certified continuation.  States may change at a seam.
    The same uniform bound is passed to all leaves of the prefix. -/
theorem attach {r b : ℕ} (prefixCost : Charge B q f a)
    (suffixCost : ∀ d t, C d t → B (r*d) (b*t)) :
    Charge C (q*r) f (a*b) := by
  intro d t hd
  rw [mul_assoc q r d, mul_assoc a b t]
  exact prefixCost _ _ (suffixCost d t hd)

#check Charge
#check terminal
#check vacant
#check affine
#check relabel
#check merge
#check attach

#print axioms Charge
#print axioms terminal
#print axioms vacant
#print axioms affine
#print axioms relabel
#print axioms merge
#print axioms attach

end
end StreamExternal
