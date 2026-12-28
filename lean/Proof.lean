import RawMap
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Finite ranking statements

Run prepare.py to generate the RawMap prerequisite before building.
See Sources.md for provenance and the mapping of the six results in
MooringExternal and BerthExternal to the source files.
-/

namespace Review
open Divergence

theorem odd_add (k n m : ℕ) :
    oddCount (k+n) m = oddCount k m + oddCount n (U^[k] m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, oddCount_succ, ih, oddCount_succ n, Nat.add_assoc,
      Nat.add_comm k n, Function.iterate_add_apply]

end Review

namespace Synthesis
open Divergence Review

theorem U_pos {x : ℕ} (h : 0 < x) : 0 < U x := by
  rcases Nat.mod_two_eq_zero_or_one x with he|ho
  · have := two_mul_U_of_even he; omega
  · have := two_mul_U_of_odd ho; omega

end Synthesis

namespace Synthesis
open Divergence Review

theorem after_one (j : ℕ) : U^[j] 1 = 1 ∨ U^[j] 1 = 2 := by
  induction j with
  | zero => exact .inl rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h <;> rw [h] <;> decide

end Synthesis

namespace Synthesis
open Divergence Review Finset

theorem raw_pos {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < U^[k] m := by
  induction k with
  | zero => exact hm
  | succ k ih => rw [Function.iterate_succ_apply']; exact U_pos ih

theorem all_odd_affine {m k : ℕ} (h : oddCount k m = k) :
    2^k*(U^[k] m+1) = 3^k*(m+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [oddCount_succ] at h
    have := oddCount_le k m
    have ho : U^[k] m%2=1 := by split at h <;> omega
    have he := two_mul_U_of_odd ho
    rw [ite_eq_left ho] at h
    have hr := ih (by omega)
    rw [Function.iterate_succ_apply',pow_succ 2,pow_succ' 3,mul_assoc,mul_assoc,
      show 2*(U (U^[k] m)+1)=3*(U^[k] m+1) by omega,← hr]
    ring

end Synthesis

namespace Synthesis
open Divergence Review Finset

theorem carry_word {k x y : ℕ} (h : parityPrefix k x = parityPrefix k y) : E k x = E k y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    have hz : (0 ∈ parityPrefix (k+1) x) ↔ 0 ∈ parityPrefix (k+1) y := by rw [h]
    simp [parityPrefix] at hz
    have hp : x%2 = y%2 := by omega
    have ht : parityPrefix k (U x) = parityPrefix k (U y) := by
      ext j
      have he : (j+1 ∈ parityPrefix (k+1) x) ↔ j+1 ∈ parityPrefix (k+1) y := by rw [h]
      simpa [parityPrefix,Function.iterate_succ_apply] using he
    have ho : oddCount k (U x) = oddCount k (U y) := congrArg Finset.card ht
    rw [E_succ,E_succ,hp,ih ht,ho]

end Synthesis

namespace Synthesis
open Divergence
variable {u k x y : ℕ}

theorem prefix_of_residue (h : x ≡ u [MOD 2^k]) :
    parityPrefix k x = parityPrefix k u := by
  have aux (w : ℕ) : parityPrefix k w = parityPrefix k (w%2^k) := by
    have hh : w%2^k + w/2^k*2^k = w := by rw [mul_comm (w/2^k),Nat.mod_add_div]
    ext i
    by_cases hi : i < k
    · have hp := U_iter_shift_parity (w%2^k) (w/2^k) k hi
      rw [hh] at hp
      simp only [parityPrefix,Finset.mem_filter,hp]
    simp [parityPrefix,hi]
  exact (aux x).trans ((congrArg (parityPrefix k) (show x%2^k = u%2^k from h)).trans
    (aux u).symm)

/-- A representative of a word can be arbitrarily large. A solution
to the affine equation automatically realizes that same parity word. -/
theorem word_reconstruction :
    2^k*y = 3^oddCount k u*x+E k u ↔
      parityPrefix k x = parityPrefix k u ∧ U^[k] x = y := by
  constructor
  · intro he
    have hh : 3^oddCount k u*x+E k u ≡ 3^oddCount k u*u+E k u [MOD 2^k] := by
      rw [Nat.ModEq,← he,← raw_aggregate_identity]
      simp
    have hc := ((by decide : Nat.Coprime 2 3).pow_left k).pow_right (oddCount k u)
    have hw := prefix_of_residue
      (Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' _ hh))
    have ha : oddCount k x = oddCount k u := congrArg Finset.card hw
    refine ⟨hw,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) ?_⟩
    rw [raw_aggregate_identity,ha,carry_word hw,he]
  rintro ⟨hw,rfl⟩
  have ha : oddCount k x = oddCount k u := congrArg Finset.card hw
  rw [raw_aggregate_identity,ha,carry_word hw]

end Synthesis

namespace Synthesis.Past
open Divergence Review
variable {r x y z d : ℕ}

def Incoming (r y x : ℕ) :=
  ∃ z, 0 < z ∧ parityPrefix r z=parityPrefix r y ∧ U^[r] z=x

theorem backward (he : U^[r] y=x+d) (hz : parityPrefix r z=parityPrefix r y)
    (ht : U^[r] z=x) :
    ∃ b, d=3^oddCount r y*b ∧ y=z+2^r*b := by
  have hy := raw_aggregate_identity r y
  rw [he,mul_add] at hy
  have hc := word_reconstruction.mpr (show parityPrefix r z=parityPrefix r y ∧ U^[r] z=x from ⟨hz,ht⟩)
  have hm : z ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^oddCount r y)
    omega
  have hb : 3^oddCount r y*(y-z)=2^r*d := by rw [Nat.mul_sub]; omega
  have hp := ((by decide : Nat.Coprime 3 2).pow_left (oddCount r y)).pow_right r
  obtain ⟨b,hb'⟩ := hp.dvd_of_dvd_mul_left (show 3^oddCount r y ∣ 2^r*d from ⟨_,hb.symm⟩)
  refine ⟨b,hb',?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^oddCount r y)
  rw [hb',mul_left_comm] at hy
  rw [mul_add]
  omega

theorem exact_incoming (he : U^[r] y=x+d) :
    Incoming r y x ↔ 3^oddCount r y ∣ d ∧ E r y < 2^r*x := by
  constructor
  · rintro ⟨z,hz,hu,hx⟩
    obtain ⟨b,hb,_⟩ := backward he hu hx
    refine ⟨⟨b,hb⟩,?_⟩
    rw [word_reconstruction.mpr (show parityPrefix r z=parityPrefix r y ∧ U^[r] z=x from ⟨hu,hx⟩)]
    exact Nat.lt_add_of_pos_left (by positivity)
  rintro ⟨⟨b,hb⟩,hh⟩
  have hy := raw_aggregate_identity r y
  rw [he,hb,mul_add,mul_left_comm (2^r) (3^oddCount r y)] at hy
  have ht : 2^r*b < y := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^oddCount r y)
    omega
  refine ⟨y-2^r*b,Nat.sub_pos_of_lt ht,?_⟩
  apply word_reconstruction.mp
  rw [Nat.mul_sub]
  omega

theorem upper_lift {b : ℕ} (hh : y ≤ 2^r*b) : U^[r] y ≤ 3^oddCount r y*b := by
  induction r generalizing y b with
  | zero => simpa using hh
  | succ r ih =>
    rw [pow_succ',mul_assoc] at hh
    rw [Function.iterate_succ_apply,oddCount_succ_left]
    rcases Nat.mod_two_eq_zero_or_one y with h|h
    · rw [ite_eq_right (by omega),zero_add]
      have := two_mul_U_of_even h
      exact ih (by omega)
    rw [ite_eq_left h,pow_add,pow_one,mul_comm 3,mul_assoc]
    apply ih
    rw [mul_left_comm]
    have := two_mul_U_of_odd h
    omega

/-- The ternary residue test is complete even with positivity required. -/
theorem incoming_iff (hx : 0 < x) (he : U^[r] y=x+d) :
    Incoming r y x ↔ 3^oddCount r y ∣ d := by
  rw [exact_incoming he]
  refine ⟨And.left,fun hd => ⟨hd,?_⟩⟩
  obtain ⟨b,hb⟩ := hd
  have hl : 2^r*b < y := by
    by_contra! hh
    have := upper_lift hh
    omega
  have hy := raw_aggregate_identity r y
  rw [he,hb,mul_add,mul_left_comm (2^r) (3^oddCount r y)] at hy
  have := Nat.mul_lt_mul_of_pos_left hl (by positivity : 0 < 3^oddCount r y)
  omega

end Synthesis.Past

namespace Synthesis.Blind
open Divergence Review Past
variable {j r z x w L e : ℕ}

theorem carry (j x : ℕ) : E j x+2^j ≤ 3^j := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have ht := Nat.pow_le_pow_right (n:=3) (by decide) (oddCount_le j (U x))
    specialize ih (U x)
    rw [E_succ,pow_succ,pow_succ]
    split <;> omega

/-- Against an all-odd suffix, the other suffix may have any pattern.
Every missing odd input brings one extra factor of three. -/
theorem suffix (ho : oddCount j x=j) (he : U^[j] w=U^[j] x)
    (hc : oddCount j w+e=j) :
    3^e*x ≤ w ∧ w < 3^e*(x+1) := by
  have hh := all_odd_affine ho
  rw [← he,mul_add,mul_one,raw_aggregate_identity,
    show (3:ℕ)^j=3^oddCount j w*3^e by rw [← pow_add,hc]] at hh
  have hu := carry j w
  have hz := Nat.pow_le_pow_right (n:=3) (by decide) (oddCount_le j w)
  have ht : 3^oddCount j w*3^e=3^j := by rw [← pow_add,hc]
  have hp : 0 < (3:ℕ)^oddCount j w := by positivity
  have hq := Nat.two_pow_pos j
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [← mul_assoc]
    rw [mul_add,mul_one] at hh
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a:=3^oddCount j w)
    rw [← mul_assoc]
    omega

end Synthesis.Blind

namespace Synthesis.Blind
open Divergence Review Past
variable {r z x w L e : ℕ}

/-- The small residual state lies in [3^e,2*3^e). If the new
multiplicative slope were too large, its positive predecessor would
have to be 1. The only visits from 1 are 1 and 2. -/
theorem limit (he : U^[r] z=w) (hz : 0 < z)
    (hl : 3^e ≤ w) (hu : w < 2*3^e) : 3^oddCount r z ≤ 2^r*3^e := by
  have ha := raw_aggregate_identity r z
  rw [he] at ha
  by_contra! hh
  have h1 : z=1 := by
    by_contra! h
    have h2 := Nat.mul_le_mul_left (3^oddCount r z) (by omega : 2 ≤ z)
    have h3 := Nat.mul_lt_mul_of_pos_left hu (Nat.two_pow_pos r)
    rw [mul_left_comm] at h3
    omega
  subst z
  have ht := after_one r
  rw [he] at ht
  have h0 : e=0 := by
    by_contra! h
    have := Nat.pow_le_pow_right (n:=3) (by decide) (by omega : 1 ≤ e)
    omega
  rw [h0,pow_zero] at hl hu hh
  rw [show w=1 by omega,mul_one,mul_one] at ha
  omega

theorem transport (hx : 0 < x) (hm : 3^L ∣ x-1) (hp : oddCount r z ≤ L+e)
    (he : U^[r] z=w) (hl : 3^e*x ≤ w) (hu : w < 3^e*(x+1)) : x ≤ z := by
  let D := 3^e*(x-1)
  have hd : 3^e*x=3^e+D := by
    unfold D
    conv => lhs; rw [show x=1+(x-1) by omega,mul_add,mul_one]
  rw [mul_add,mul_one] at hu
  have h3 : 0 < (3:ℕ)^e := by positivity
  have hev : U^[r] z=w-D+D := by omega
  have hdiv : 3^oddCount r z ∣ D := by
    apply (pow_dvd_pow 3 hp).trans
    rw [pow_add,mul_comm]
    exact Nat.mul_dvd_mul_left _ hm
  obtain ⟨y,hy,hv,hh⟩ := (incoming_iff (by omega : 0 < w-D) hev).mpr hdiv
  obtain ⟨b,hb,hz⟩ := backward hev hv hh
  have hs := limit hh hy (by omega : 3^e ≤ w-D) (by omega)
  rw [show oddCount r y=oddCount r z from congrArg Finset.card hv] at hs
  have ht := Nat.mul_le_mul_right b hs
  rw [← hb,mul_comm (2^r),mul_assoc] at ht
  have hw : x-1 ≤ 2^r*b := Nat.le_of_mul_le_mul_left ht h3
  omega

end Synthesis.Blind

namespace Synthesis.Blind
open Divergence Review Past
variable {r j z x L : ℕ}

/-- The blind class travels through an arbitrary initial run of odd inputs.
The rival path may be longer or shorter and may have any parity pattern. -/
theorem travel (hx : 0 < x) (hm : 3^L ∣ x-1) (ho : oddCount j x=j)
    (he : U^[r] z=U^[j] x) (hp : oddCount r z ≤ L+j) : x ≤ z := by
  rcases le_total j r with hl|hl
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Function.iterate_add_apply] at he
    rw [Nat.add_comm j,odd_add] at hp
    obtain ⟨e,he'⟩ := Nat.exists_eq_add_of_le (oddCount_le j (U^[i] z))
    have hs := suffix ho he he'.symm
    exact transport hx hm (by omega : oddCount i z ≤ L+e) rfl hs.1 hs.2
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Function.iterate_add_apply] at he
  rw [Nat.add_comm r,odd_add] at ho
  have ht := oddCount_le i x
  have hu := oddCount_le r (U^[i] x)
  obtain ⟨e,he'⟩ := Nat.exists_eq_add_of_le (oddCount_le r z)
  have hh := suffix (by omega : oddCount r (U^[i] x)=r) he he'.symm
  have hi : x ≤ U^[i] x := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
    rw [raw_aggregate_identity,show oddCount i x=i by omega]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)).trans
      (Nat.le_add_right _ _)
  exact (hi.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < (3:ℕ)^e))).trans hh.1

end Synthesis.Blind

namespace Synthesis.Blind
open Divergence Review Past
variable {r z x L : ℕ}

theorem ratio (hr : 0 < r) (hz : 0 < z) (he : U^[r] z=1) :
    4*3^oddCount r z ≤ 3*2^r := by
  have hu := raw_aggregate_identity r z
  rw [he,mul_one] at hu
  by_cases h : z=1
  · subst z
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [E_succ,oddCount_succ_left,ite_eq_left (by decide : 1%2=1),
      ite_eq_right (by decide : ¬ 1%2=0),pow_add,pow_one,mul_one] at hu
    rw [oddCount_succ_left,ite_eq_left (by decide : 1%2=1),pow_add,pow_one]
    omega
  have := Nat.mul_le_mul_left (3^oddCount r z) (by omega : 2 ≤ z)
  omega

theorem sharp (b : ℕ) :
    U^[2] (4*b+1)=3*b+1 ∧ 3 ∣ 3*b+1-1 ∧ oddCount 2 (4*b+1)=1 ∧
      4*(3*b+1)=3*(4*b+1)+1 := by
  have ht : U (4*b+1)=6*b+2 := by
    have := two_mul_U_of_odd (show (4*b+1)%2=1 by omega)
    omega
  have hh := two_mul_U_of_even (show (6*b+2)%2=0 by omega)
  rw [Function.iterate_succ_apply,Function.iterate_one,oddCount_succ_left,ht,
    oddCount_succ_left,ite_eq_left (by omega),ite_eq_right (by omega)]
  simp
  all_goals omega

end Synthesis.Blind

namespace Synthesis.Bits

abbrev Word := List Bool

def count : Word → ℕ
  | [] => 0
  | b :: w => b.toNat + count w

def offset : Word → ℕ
  | [] => 0
  | b :: w => b.toNat * 3^count w + 2*offset w

@[simp] theorem count_append (u v : Word) :
    count (u ++ v) = count u + count v := by
  induction u with
  | nil => simp [count]
  | cons b w ih => simp [count,ih,add_assoc]

theorem offset_append (u v : Word) :
    offset (u ++ v) = 3^count v * offset u + 2^u.length * offset v := by
  induction u with
  | nil => simp [offset]
  | cons b w ih =>
    simp only [List.cons_append,offset,count_append,ih,List.length_cons,pow_add,pow_succ]
    ring

end Synthesis.Bits

namespace Synthesis.Bits
open Divergence

def parities : ℕ → ℕ → Word
  | 0,_ => []
  | k+1,x => decide (x%2 = 1) :: parities k (U x)

@[simp] theorem parities_len (k x : ℕ) : (parities k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [parities,ih]

theorem parities_split (k j x : ℕ) :
    parities (k+j) x = parities k x ++ parities j (U^[k] x) := by
  induction k generalizing x with
  | zero => simp [parities]
  | succ k ih =>
    rw [Nat.succ_add,parities,parities,ih,Function.iterate_succ_apply,List.cons_append]

@[simp] theorem parities_count (k x : ℕ) : count (parities k x) = oddCount k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [parities,count,oddCount_succ_left,ih]
    by_cases h : x%2 = 1 <;> simp [h]

theorem parities_offset (k x : ℕ) : offset (parities k x) = E k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [parities,offset,parities_count,ih,E_succ]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h]

end Synthesis.Bits

namespace Synthesis.Reset
open Divergence Review

theorem split_E (i j w : ℕ) : E (i+j) w =
    3^oddCount j (U^[i] w)*E i w+2^i*E j (U^[i] w) := by
  rw [← Bits.parities_offset,Bits.parities_split,Bits.offset_append,
    Bits.parities_count,Bits.parities_len,Bits.parities_offset,Bits.parities_offset]

end Synthesis.Reset

namespace Synthesis.Charge
open Divergence Review Finset
noncomputable section
variable {m i k : ℕ}

def q (m i : ℕ) : ℝ := 2^i/(3:ℝ)^oddCount i m
def cost (m i : ℕ) : ℝ := (E i m:ℝ)/3^oddCount i m

theorem pos (m i : ℕ) : 0 < q m i := by unfold q;positivity
theorem nonneg (m i : ℕ) : 0 ≤ cost m i := by unfold cost;positivity
@[simp] theorem initial (m : ℕ) : q m 0=1 := by simp [q]

theorem step (m i : ℕ) :
    (q m (i+1)=2*q m i ∧ cost m (i+1)=cost m i) ∨
    (q m (i+1)=2*q m i/3 ∧ cost m (i+1)=cost m i+q m i/3) := by
  unfold q cost
  rw [oddCount_succ,Reset.split_E]
  rcases Nat.mod_two_eq_zero_or_one (U^[i] m) with he|ho
  · left
    rw [ite_eq_right (by omega),Nat.add_zero,oddCount_succ_left,ite_eq_right (by omega),
      E_succ_even he]
    simp [pow_succ]
    ring
  right
  rw [ite_eq_left ho,oddCount_succ_left,ite_eq_left ho,E_succ_odd ho]
  simp [pow_succ]
  constructor <;> field_simp

theorem endpoint (m k : ℕ) :
    q m k*(U^[k] m:ℝ)=m+cost m k := by
  have hh : (2:ℝ)^k*(U^[k] m:ℝ)=3^oddCount k m*m+E k m := by
    exact_mod_cast raw_aggregate_identity k m
  unfold q cost
  field_simp
  linarith only [hh]

end
end Synthesis.Charge

namespace OvertakeExternal
open Finset Divergence Synthesis Review Synthesis.Charge
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

variable {A K m i y r z t u : ℕ} {δ : ℝ}

/-- The first point need not be above the floor. -/
theorem budget (size : m ≤ 2*A) (room : i ≤ A)
    (high : ∀ j, 0 < j → j ≤ i → A ≤ U^[j] m) : Charge.cost m i ≤ (i:ℝ) := by
  induction i with
  | zero => simp [Charge.cost]
  | succ i ih =>
    have h := ih (by omega) (fun j a b => high j a (by omega))
    have bound : q m i ≤ 3 := by
      by_cases e : i = 0
      · rw [e,initial]; norm_num
      have hl := mul_le_mul_of_nonneg_left
        (Nat.cast_le (α:=ℝ) |>.mpr (high i (by omega) (by omega))) (Charge.pos m i).le
      rw [endpoint] at hl
      apply le_of_mul_le_mul_right _ (show (0:ℝ)<A by exact_mod_cast (by omega : 0<A))
      have hs : (m:ℝ) ≤ 2*A := by exact_mod_cast size
      linarith only [hl,h,hs,Nat.cast_le (α:=ℝ) |>.mpr (show i ≤ A by omega)]
    rcases Charge.step m i with ⟨_,he⟩|⟨_,he⟩ <;> push_cast <;> linarith only [he,h,bound]

end
end OvertakeExternal

namespace MooringExternal
open Divergence Review Synthesis Synthesis.Past

variable {n d h e y b z w j r : ℕ}

/-- In the projected interval the only cheap sources are the two
shortest returns from 1. Here b is the integral displacement unit. -/
theorem projected (hn : 7 ≤ n) (hy : 0 < y) (he : U^[h] y = w)
    (hl : 3^e ≤ w) (hu : w < 2*3^e)
    (hb : 3^e*(n-1) = 3^oddCount h y*b) (hz : z = y+2^h*b) :
    (h=0 ∧ e=0 ∧ z=n) ∨
    (h=2 ∧ e=0 ∧ oddCount h y=1 ∧ 3*z+1=4*n) ∨
    (3*3^oddCount h y < 2*(2^h*3^e) ∧ 3*n+1 < 2*z) := by
  by_cases h1 : y=1
  · subst y
    have ho := after_one h
    have : e=0 := by
      by_contra! ha
      have := Nat.pow_le_pow_right (n:=3) (by decide) (by omega : 1 ≤ e)
      omega
    subst e
    rw [pow_zero] at hu hb ⊢
    rw [one_mul] at hb
    have hw : w=1 := by omega
    rw [hw] at he
    rcases h with _|_|h
    · left
      simp at hb hz
      omega
    · exact absurd he (by decide)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show U (U 1) = 1 by decide] at he
    have hc : oddCount (h+2) 1 = 1+oddCount h 1 := by
      rw [oddCount_succ_left,oddCount_succ_left,show U (U 1) = 1 by decide,
        ite_eq_left (by decide),ite_eq_right (by decide),zero_add]
    rcases eq_or_ne h 0 with hh|hh
    · subst h
      right; left
      rw [show oddCount 2 1 = 1 by decide] at hb ⊢
      norm_num at hb hz ⊢
      omega
    right; right
    have ht := Blind.ratio (Nat.pos_of_ne_zero hh) (by decide : 0 < 1) he
    have hm := Nat.mul_le_mul_right b ht
    rw [hc,pow_add,pow_one,mul_assoc] at hb
    rw [pow_add 2 h 2,mul_comm (2^h),mul_assoc] at hz
    rw [hc,pow_add,pow_one,pow_add 2 h 2]
    have := Nat.two_pow_pos h
    simp only [mul_one]
    rw [mul_assoc,mul_assoc] at hm
    omega
  right; right
  have ha := raw_aggregate_identity h y
  rw [he] at ha
  have cost : 3*3^oddCount h y < 2*(2^h*3^e) := by
    have hp : 0 < (3:ℕ)^oddCount h y := by positivity
    by_cases hh : e=0
    · subst e
      rw [pow_zero] at hl hu ⊢
      rw [show w=1 by omega,mul_one] at ha
      have := Nat.mul_le_mul_left (3^oddCount h y) (by omega : 2 ≤ y)
      omega
    have h3 := Nat.pow_le_pow_right (n:=3) (by decide) (by omega : 1 ≤ e)
    have hy3 : 3 ≤ y := by
      by_contra! h2
      have h' : U^[h+1] 1 = w := by
        rw [Function.iterate_succ_apply,show U 1 = y by rw [show y=2 by omega]; decide,he]
      have := after_one (h+1)
      omega
    have lo := Nat.mul_le_mul_left (3^oddCount h y) hy3
    have up := Nat.mul_lt_mul_of_pos_left hu (Nat.two_pow_pos h)
    rw [mul_left_comm] at up
    omega
  have pb : 0 < b := by
    by_contra! h0
    rw [show b=0 by omega,mul_zero] at hb
    have : 0 < 3^e*(n-1) := Nat.mul_pos (by positivity) (by omega)
    omega
  have hm := Nat.mul_lt_mul_of_pos_right cost pb
  rw [mul_assoc,← hb,mul_left_comm 3,mul_assoc 2,mul_comm (2^h),mul_assoc (3^e),
    mul_left_comm 2] at hm
  have := Nat.lt_of_mul_lt_mul_left hm
  exact ⟨cost,by omega⟩

/-- Clocks at least as long as the all-odd reference segment. A missing
odd step in the common-length suffix rules out both cheap cases. -/
theorem late (hn : 7 ≤ n) (hm : 3^d ∣ n-1) (ho : oddCount j n=j)
    (he : U^[j+h] z=U^[j] n) (hp : oddCount (j+h) z ≤ d+j) :
    (h=0 ∧ z=n) ∨
    (h=2 ∧ oddCount (j+h) z=j+1 ∧ 3*z+1=4*n) ∨
    (3*(2^j*3^oddCount (j+h) z) < 2*(2^(j+h)*3^j) ∧ 3*n+1 < 2*z) := by
  rw [Function.iterate_add_apply] at he
  obtain ⟨e,ef⟩ := Nat.exists_eq_add_of_le (oddCount_le j (U^[h] z))
  obtain ⟨hl,hu⟩ := Blind.suffix ho he ef.symm
  have part : oddCount (j+h) z = oddCount h z + oddCount j (U^[h] z) := by
    rw [Nat.add_comm j,odd_add]
  let D := 3^e*(n-1)
  have hd : 3^e*n=3^e+D := by
    unfold D
    conv => lhs; rw [show n=1+(n-1) by omega,mul_add,mul_one]
  rw [mul_add,mul_one] at hu
  have h3 : 0 < (3:ℕ)^e := by positivity
  have hv : U^[h] z=U^[h] z-D+D := by omega
  have div : 3^oddCount h z ∣ D := by
    apply (pow_dvd_pow 3 (by omega : oddCount h z ≤ d+e)).trans
    rw [pow_add,mul_comm]
    exact Nat.mul_dvd_mul_left _ hm
  obtain ⟨y,hy,hp',hh⟩ := (incoming_iff (by omega : 0 < U^[h] z-D) hv).mpr div
  obtain ⟨b,hb,hz⟩ := backward hv hp' hh
  have count : oddCount h y=oddCount h z := congrArg Finset.card hp'
  rw [← count] at hb
  rcases projected hn hy hh (by omega : 3^e ≤ U^[h] z-D) (by omega) hb hz with H|H|H
  · exact .inl ⟨H.1,H.2.2⟩
  · exact .inr (.inl ⟨H.1,by omega,H.2.2.2⟩)
  refine .inr (.inr ⟨?_,H.2⟩)
  have t := Nat.mul_lt_mul_of_pos_left H.1
    (show 0 < 2^j*3^oddCount j (U^[h] z) by positivity)
  rw [count] at t
  rw [part,pow_add,pow_add 2,show (3:ℕ)^j=3^oddCount j (U^[h] z)*3^e by rw [← pow_add,← ef]]
  convert t using 1 <;> ring

/-- For shorter clocks equality at the threshold requires deleting
just the first input and no odd step from the matching suffix. -/
theorem early (ho : oddCount j n=j)
    (he : U^[r] z=U^[j] n) (hr : r < j) :
    (j=r+1 ∧ z=U n ∧ oddCount r z=r) ∨
    (3*(2^j*3^oddCount r z) < 2*(2^r*3^j) ∧ 3*n+1 < 2*z) := by
  obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le hr
  rw [show r.succ+i=r+(i+1) by omega] at eq
  subst j
  rw [Function.iterate_add_apply,Function.iterate_succ_apply] at he
  rw [Nat.add_comm r,odd_add,oddCount_succ_left,Function.iterate_succ_apply] at ho
  have hi := oddCount_le i (U n)
  have hs := oddCount_le r (U^[i] (U n))
  have hn' : n%2=1 := by split at ho <;> omega
  rw [ite_eq_left hn'] at ho
  have hU := two_mul_U_of_odd hn'
  obtain ⟨e,ef⟩ := Nat.exists_eq_add_of_le (oddCount_le r z)
  obtain ⟨hl,hu⟩ := Blind.suffix (by omega : oddCount r (U^[i] (U n))=r) he ef.symm
  by_cases good : i=0 ∧ e=0
  · obtain ⟨rfl,rfl⟩ := good
    simp only [pow_zero,one_mul,Function.iterate_zero_apply] at hl hu
    left
    exact ⟨rfl,by omega,by omega⟩
  have bigger : 2^i < 3^e*3^i := by
    rcases eq_or_ne i 0 with ti|ti
    · rw [ti,pow_zero,pow_zero,mul_one]
      have := Nat.pow_le_pow_right (n:=3) (by decide) (by omega : 1 ≤ e)
      omega
    exact (Nat.pow_lt_pow_left (by decide : 2 < 3) ti).trans_le
      (Nat.le_mul_of_pos_left _ (by positivity))
  right
  constructor
  · have h := Nat.mul_lt_mul_of_pos_left bigger
      (show 0 < 6*2^r*3^oddCount r z by positivity)
    rw [pow_add,pow_add 3,pow_succ,pow_succ,
      show (3:ℕ)^r = 3^oddCount r z*3^e by rw [← pow_add,← ef]]
    convert h using 1 <;> ring
  have t := all_odd_affine (by omega : oddCount i (U n)=i)
  have ge : 3^i * U n ≤ 2^i * U^[i] (U n) := by
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) i
    rw [mul_add,mul_one,mul_add,mul_one] at t
    omega
  have b := Nat.mul_lt_mul_of_pos_right bigger (by omega : 0 < U n)
  rw [mul_assoc] at b
  have g := b.trans_le (Nat.mul_le_mul_left _ ge)
  rw [mul_left_comm] at g
  have := Nat.lt_of_mul_lt_mul_left g
  omega

/-- All clocks are allowed. The first three distinct (source, clock)
pairs are in the same strict order by source and by multiplier. The two
extra pairs are realized, including the zero clock when j = 1. -/
theorem ranking (hn : 7 ≤ n) (hd : 0 < d) (hm : 3^d ∣ n-1)
    (hj : 0 < j) (ho : oddCount j n=j) :
    let u := (4*n-1)/3
    U^[j+2] u=U^[j] n ∧ oddCount (j+2) u=j+1 ∧
    U^[j-1] (U n)=U^[j] n ∧ oddCount (j-1) (U n)=j-1 ∧
    n < u ∧ u < U n ∧
    ∀ z r, U^[r] z=U^[j] n → oddCount r z ≤ d+j →
      (r=j ∧ z=n) ∨ (r=j+2 ∧ z=u) ∨ (r=j-1 ∧ z=U n) ∨
        (3*(2^j*3^oddCount r z) < 2*(2^r*3^j) ∧ U n < z) := by
  have div : 3 ∣ n-1 := by simpa using (pow_dvd_pow 3 (show 1 ≤ d from hd)).trans hm
  obtain ⟨b,hb⟩ := div
  have eq : n=3*b+1 := by omega
  obtain ⟨a,_,c,_⟩ := Blind.sharp b
  have hu : (4*n-1)/3=4*b+1 := by omega
  rw [← eq,← hu] at a
  rw [← hu] at c
  have tail : U^[j-1] (U n)=U^[j] n ∧ oddCount (j-1) (U n)=j-1 ∧ n%2=1 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [Function.iterate_succ_apply,Nat.succ_sub_one]
    rw [oddCount_succ_left] at ho
    have := oddCount_le t (U n)
    split at ho <;> omega
  have un := two_mul_U_of_odd tail.2.2
  refine ⟨?_,?_,tail.1,tail.2.1,by omega,by omega,?_⟩
  · rw [Function.iterate_add_apply,a]
  · rw [Nat.add_comm j,odd_add,a,c,ho,add_comm]
  intro z r he hp
  rcases lt_or_ge r j with hr|hr
  · rcases early ho he hr with t|t
    · exact .inr (.inr (.inl ⟨by omega,t.2.1⟩))
    exact .inr (.inr (.inr ⟨t.1,by omega⟩))
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hr
  rcases late hn hm ho he hp with t|t|t
  · exact .inl ⟨by omega,t.2⟩
  · exact .inr (.inl ⟨by omega,by omega⟩)
  exact .inr (.inr (.inr ⟨t.1,by omega⟩))

#check projected
#check late
#check early
#check ranking

#print axioms projected
#print axioms late
#print axioms early
#print axioms ranking

end MooringExternal

namespace BerthExternal
open Divergence Review Synthesis Synthesis.Charge

variable {n d k h z r j : ℕ}

/-- A small source hitting the last target must arrive before h.
Intermediate drops are handled by descent on the remaining clock. -/
theorem small (hn : 7 ≤ n) (hm : 3^d ∣ n-1) (ho : oddCount k n=k)
    (hh : 0 < h) (room : h ≤ n)
    (rare : ∀ y t, h ≤ t → y ≤ 2*n → U^[t] y=U^[k] n → 3 < q y h)
    (short : ∀ y t, t < h → U^[t] y=U^[k] n → q y t ≤ 3*q n k →
      oddCount t y ≤ d+k)
    (low : z ≤ 2*n) (hit : U^[r] z=U^[k] n) :
    r < h ∧ oddCount r z ≤ d+k ∧ n ≤ z := by
  induction r using Nat.strong_induction_on generalizing z with
  | h r ih =>
    have size : (z:ℝ) ≤ 2*n := by exact_mod_cast low
    have high : ∀ i, 0 < i → i ≤ r → n ≤ U^[i] z := by
      intro i hi le
      by_contra! bad
      have e : U^[r-i] (U^[i] z)=U^[k] n := by
        rw [← Function.iterate_add_apply,Nat.sub_add_cancel le,hit]
      exact bad.not_ge (ih (r-i) (by omega) (by omega : U^[i] z ≤ 2*n) e).2.2
    have early : r < h := by
      by_contra! late
      have b := OvertakeExternal.budget low room (fun i a l => high i a (l.trans late))
      have w := mul_lt_mul_of_pos_right (rare _ _ late low hit)
        (show 0 < (U^[h] z:ℝ) by exact_mod_cast (show 0 < U^[h] z by have := high h hh late; omega))
      rw [endpoint] at w
      linarith only [w,b,Nat.cast_le (α:=ℝ) |>.mpr (high h hh late),
        Nat.cast_le (α:=ℝ) |>.mpr room,size]
    have cap : q z r ≤ 3*q n k := by
      have b := OvertakeExternal.budget low (early.le.trans room) high
      apply le_of_mul_le_mul_right _ (show 0 < (U^[k] n:ℝ) by
        exact_mod_cast raw_pos (by omega : 0 < n) k)
      rw [mul_assoc,endpoint,← hit,endpoint]
      linarith only [b,nonneg n k,Nat.cast_le (α:=ℝ) |>.mpr (early.le.trans room),
        size]
    have count := short _ _ early hit cap
    exact ⟨early,count,Blind.travel (by omega) hm ho hit count⟩

/-- A single last target suffices for all preceding dates. Neither
the incoming clock nor its odd count is bounded in the conclusion. -/
theorem whole (hn : 7 ≤ n) (hd : 0 < d) (hm : 3^d ∣ n-1)
    (ho : oddCount k n=k) (hh : 0 < h) (room : h ≤ n)
    (rare : ∀ y t, h ≤ t → y ≤ 2*n → U^[t] y=U^[k] n → 3 < q y h)
    (short : ∀ y t, t < h → U^[t] y=U^[k] n → q y t ≤ 3*q n k →
      oddCount t y ≤ d+k)
    (hj : 0 < j) (jk : j ≤ k) :
    let u := (4*n-1)/3
    U^[j+2] u=U^[j] n ∧ oddCount (j+2) u=j+1 ∧
    U^[j-1] (U n)=U^[j] n ∧ oddCount (j-1) (U n)=j-1 ∧
    n < u ∧ u < U n ∧
    ∀ z r, U^[r] z=U^[j] n →
      (r=j ∧ z=n) ∨ (r=j+2 ∧ z=u) ∨ (r=j-1 ∧ z=U n) ∨
        (3*(2^j*3^oddCount r z) < 2*(2^r*3^j) ∧ U n < z) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le jk
  have sum := ho
  rw [odd_add] at sum
  have := oddCount_le j n
  have := oddCount_le i (U^[j] n)
  have full : oddCount j n=j := by omega
  have hodd : n%2=1 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have := oddCount_le a (U n)
    rw [oddCount_succ_left] at full
    split at full <;> omega
  have hU := two_mul_U_of_odd hodd
  obtain ⟨a,b,c,l,h₁,h₂,rank⟩ := MooringExternal.ranking hn hd hm hj full
  refine ⟨a,b,c,l,h₁,h₂,?_⟩
  intro z r hit
  rcases le_or_gt z (U n) with low|high
  · have e : U^[r+i] z = U^[j+i] n := by
      rw [Nat.add_comm r,Nat.add_comm j,Function.iterate_add_apply,
        Function.iterate_add_apply,hit]
    have count := (small hn hm ho hh room rare short (by omega : z ≤ 2*n) e).2.1
    rw [odd_add,hit] at count
    exact rank _ _ hit (by omega)
  refine .inr (.inr (.inr ⟨?_,high⟩))
  have ge : 3^oddCount r z * z ≤ 2^r * U^[j] n := by
    rw [← hit,raw_aggregate_identity]
    exact Nat.le_add_right _ _
  suffices 3*(2^j*3^oddCount r z)*(n+1) < 2*(2^r*3^j)*(n+1) from
    Nat.lt_of_mul_lt_mul_right this
  calc
    _ = 2^j*3^oddCount r z*(3*(n+1)) := by ring
    _ ≤ 2^j*3^oddCount r z*(2*z) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*2^j*(3^oddCount r z*z) := by ring
    _ < 2*2^j*(2^r*(U^[j] n+1)) := Nat.mul_lt_mul_of_pos_left
      (ge.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos r))) (by positivity)
    _ = 2*2^r*(2^j*(U^[j] n+1)) := by ring
    _ = _ := by rw [all_odd_affine full]; ring

#check small
#check whole
#print axioms small
#print axioms whole
end BerthExternal
