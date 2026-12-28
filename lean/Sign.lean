import Proof
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Order.Monotone.Basic

/-!
# Finite comparisons for reciprocal prices near a dyadic boundary
-/

namespace Synthesis.Route
open Divergence Review Charge

theorem compose (y r i : ℕ) : q y (r+i)=q y r*q (U^[r] y) i := by
  rw [q,q,q,odd_add,pow_add,pow_add,div_mul_div_comm]

end Synthesis.Route

namespace RailsExternal
open Finset Divergence Review Synthesis Synthesis.Charge
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

theorem edge (x : ℕ) :
    Monotone (Charge.cost x) ∧ Monotone (fun i => Charge.cost x i + q x i) := by
  constructor <;> apply monotone_nat_of_le_succ <;> intro j <;>
    rcases Charge.step x j with ⟨u,v⟩|⟨u,v⟩ <;>
    linarith only [u,v,Charge.pos x j]

end
end RailsExternal

namespace LaplaceExternal
open Finset Divergence Synthesis Review
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {A S I : Finset ℕ} {x i j t z p : ℕ} {a L Y B M δ v : ℝ}

/-- One finite-day reading. All sources share the same observation day. -/
def value (t x : ℕ) := Charge.q x t * (U^[t] x : ℝ)

theorem common (hit : U^[i] x = z) (count : oddCount i x = p) (r : ℕ) :
    value (i+r) x = (2:ℝ)^i / 3^p * value r z := by
  unfold value
  rw [Route.compose, Nat.add_comm i r, Function.iterate_add_apply, hit, mul_assoc]
  rw [Charge.q,count]

end
end LaplaceExternal

namespace RippleExternal
open Finset Divergence Review Synthesis LaplaceExternal
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

theorem shift (t x : ℕ) :
    value (t+1) x = (if x % 2 = 1 then 2/3 else (2:ℝ)) * value t (U x) := by
  rw [Nat.add_comm t, LaplaceExternal.common (i:=1) (x:=x)
    (show U^[1] x = U x from rfl) (p:=oddCount 1 x) rfl t]
  have h := oddCount_succ_left 0 x
  rw [h, oddCount_zero, Nat.add_zero]
  split <;> norm_num

end
end RippleExternal

namespace BeaconExternal
open Finset Divergence Synthesis Review LaplaceExternal RippleExternal
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

variable {A I : Finset ℕ} {i j t d z : ℕ} {L a B δ : ℝ}

/-- The actual price is nondecreasing under a longer common observation clock. -/
theorem price_le (x : ℕ) (h : i ≤ j) : value i x ≤ value j x := by
  simp only [value, Charge.endpoint]
  exact add_le_add_right ((RailsExternal.edge x).1 h) _

end
end BeaconExternal

namespace SignExternal
open Finset Divergence Synthesis Review LaplaceExternal
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

variable {A : Finset ℕ} {x z m k d : ℕ}

/-- The actual clock can run d days past the binary cutoff. Being strictly
to its left keeps the price error proportional to the original distance. -/
theorem below (hz : z = 2^m*k) (hx : x < z) :
    value (m+d) x - z ≤ 2^d*((z:ℝ)-x) := by
  subst z
  induction m generalizing x k with
  | zero =>
    simp only [Nat.zero_add,pow_zero,one_mul] at hx ⊢
    have hb : Charge.cost x d < 2 ^ d := by
      rw [Charge.cost,div_lt_iff₀ (by positivity),mul_comm]
      exact_mod_cast E_lt d x
    rw [value,Charge.endpoint]
    have h : (x:ℝ)+1 ≤ k := by exact_mod_cast hx
    have inc : (2:ℝ)^d ≤ 2^d*((k:ℝ)-x) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  | succ m ih =>
    rw [pow_succ',mul_assoc] at hx ⊢
    rw [Nat.succ_add,RippleExternal.shift]
    rcases Nat.mod_two_eq_zero_or_one x with he|ho
    · rw [ite_eq_right (by omega)]
      have e : 2 * U x = x := by rw [U_of_even he]; omega
      have a := ih (x:=U x) (k:=k) (by omega)
      have er : 2*(U x:ℝ) = x := by exact_mod_cast e
      push_cast at a ⊢
      linarith only [a,congrArg (fun v : ℝ => (2:ℝ)^d*v) er]
    · rw [ite_eq_left ho]
      have e := two_mul_U_of_odd ho
      have a := ih (x:=U x) (k:=3*k) (by rw [mul_left_comm]; omega)
      have er : 2*(U x:ℝ) = 3*x+1 := by exact_mod_cast e
      push_cast at a ⊢
      linarith only [a,congrArg (fun v : ℝ => (2:ℝ)^d*v) er,
        show 0 ≤ (2:ℝ)^d by positivity]

/-- A sharp contrast at the first odd input of a multiple of 2^m. -/
theorem spike (hz : z = 2^m*k) (hk : k % 2 = 1) (hd : 0 < d) :
    (z:ℝ) + 2^m/3 ≤ value (m+d) z := by
  subst z
  apply le_trans _ (BeaconExternal.price_le _ (Nat.add_le_add_left hd m : m+1 ≤ m+d))
  induction m with
  | zero =>
    simp only [pow_zero,one_mul,Nat.zero_add]
    rw [RippleExternal.shift, ite_eq_left hk]
    have he : 2*(U k:ℝ) = 3*k+1 := by exact_mod_cast two_mul_U_of_odd hk
    simp only [value, Charge.initial, one_mul, Function.iterate_zero_apply]
    linarith
  | succ m ih =>
    rw [show 2^(m+1)*k = 2*(2^m*k) by ring, RippleExternal.shift]
    have he : 2*(2^m*k)%2 = 0 := by omega
    rw [ite_eq_right (by omega),U_of_even he,Nat.mul_div_cancel_left _ (by decide),
        Nat.cast_mul, Nat.cast_ofNat,pow_succ]
    linarith only [ih]

/-- A pointwise estimate for scaled reciprocal differences. -/
theorem close {w B : ℝ} (p : 0 < (z:ℝ)) (h : (z:ℝ) ≤ 2*w)
    (e : |w-z| ≤ B) :
    |(z:ℝ)^2 * ((z:ℝ)⁻¹ - w⁻¹)| ≤ 2*B := by
  have pw : 0 < w := by linarith
  rw [show (z:ℝ)^2 * ((z:ℝ)⁻¹ - w⁻¹) = (z:ℝ)/w*(w-z) by field_simp,
      abs_mul,abs_of_pos (div_pos p pw)]
  exact mul_le_mul ((div_le_iff₀ pw).mpr h) e (abs_nonneg _) (by norm_num)

/-- No balanced local test with a negative coefficient at the right
endpoint can be nonpositive on all such blocks. The same data work at
every delay satisfying the final strict inequality. -/
theorem positive (hz : z = 2^m*k) (hk : k % 2 = 1) (hd : 0 < d)
    (b : ℕ → ℝ) (W L : ℝ) (pw : 0 < W) (pl : 0 ≤ L)
    (bal : ∑ x ∈ A, b x = W)
    (block : ∀ x ∈ A, x < z ∧ z ≤ 2*x ∧ (z:ℝ)-x ≤ L)
    (room : (∑ x ∈ A, |b x|) * (2*(2^d*L)) < W*(2^m/4)) :
    W * (value (m+d) z)⁻¹ < ∑ x ∈ A, b x * (value (m+d) x)⁻¹ := by
  have km : 1 ≤ k := by omega
  have sm : (2:ℝ)^m ≤ z := by
    exact_mod_cast (show 2^m ≤ z by rw [hz]; exact Nat.le_mul_of_pos_right _ km)
  have p : 0 < (z:ℝ) := lt_of_lt_of_le (by positivity) sm
  let D := fun x => (z:ℝ)^2 * ((z:ℝ)⁻¹ - (value (m+d) x)⁻¹)
  have bottom : 2^m/4 ≤ D z := by
    have sp := spike hz hk hd
    have vp : 0 < value (m+d) z := lt_of_lt_of_le (by positivity) sp
    unfold D
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left sp (show 0 ≤ 4*(z:ℝ)-2^m by linarith),
      mul_le_mul_of_nonneg_left sm (show 0 ≤ (2:ℝ)^m by positivity)]
  have others (x) (hx : x ∈ A) : |D x| ≤ 2*(2^d*L) := by
    obtain ⟨l,r,e⟩ := block x hx
    have rr : (z:ℝ) ≤ 2*x := by exact_mod_cast r
    have fl : (x:ℝ) ≤ value (m+d) x := by
      rw [value,Charge.endpoint]
      exact le_add_of_nonneg_right (Charge.nonneg _ _)
    apply close p (by linarith : (z:ℝ) ≤ 2*value (m+d) x)
    apply abs_le.mpr
    constructor
    · have h := le_mul_of_one_le_left pl (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=d))
      linarith
    · exact (below (d:=d) hz l).trans (mul_le_mul_of_nonneg_left e (by positivity))
  have main : ∑ x ∈ A, b x * D x < W * D z := by
    apply lt_of_le_of_lt _ (room.trans_le (mul_le_mul_of_nonneg_left bottom pw.le))
    rw [sum_mul]
    apply sum_le_sum
    intro x hx
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (others x hx) (abs_nonneg _)
  simp only [D,← mul_assoc] at main
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (z:ℝ)^2 by positivity)
  have eq : ∑ x ∈ A, b x * (z:ℝ)^2 * ((z:ℝ)⁻¹ - (value (m+d) x)⁻¹) =
      W*(z:ℝ)^2*(z:ℝ)⁻¹ - (z:ℝ)^2 * ∑ x ∈ A, b x * (value (m+d) x)⁻¹ := by
    rw [← bal, sum_mul, sum_mul, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [eq] at main
  linarith only [main]

#check below
#check spike
#check close
#check positive

#print axioms below
#print axioms spike
#print axioms close
#print axioms positive

end
end SignExternal
