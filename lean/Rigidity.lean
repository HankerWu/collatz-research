import RawMap
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace Synthesis.Force
variable {n b d v : ℕ}

/-- Lift one ternary digit by an exponent increment. -/
theorem bump (he : 2^d*v+1=3^(n+1)*b) :
    ∃ c, 2^(d+2*3^n)*v+1=3^(n+1)*c ∧ (c+1)%3=b%3 := by
  obtain ⟨z,hz⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq
    (R:=ℕ) (u:=3) (v:=3) (by decide : Nat.Prime 3) (by decide) (by decide) 1 n
  have hw : (2:ℕ)^(2*3^n)=1+3^(n+1)*(1+3*z) := by
    rw [pow_mul,pow_succ]
    exact hz
  refine ⟨b+2^d*v*(1+3*z),?_,?_⟩
  · rw [pow_add,hw]
    linarith only [he]
  have hv : 3 ∣ 2^d*v+1 := by rw [he,pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rw [show b+2^d*v*(1+3*z)+1=b+(2^d*v+1)+3*(2^d*v*z) by ring,
    Nat.add_mul_mod_self_left,Nat.add_mod,Nat.mod_eq_zero_of_dvd hv,add_zero,Nat.mod_mod]

theorem power_for (hv : v%3 ≠ 0) (n : ℕ) :
    ∃ d, d < 2*3^n ∧ 3^(n+1) ∣ 2^d*v+1 := by
  induction n with
  | zero =>
    by_cases h : v%3=2
    · exact ⟨0,by decide,by simp only [pow_zero,one_mul];omega⟩
    exact ⟨1,by decide,by simp only [pow_one];omega⟩
  | succ n ih =>
    obtain ⟨d,hd,b,hb⟩ := ih
    obtain ⟨c,hc,h1⟩ := bump hb
    obtain ⟨u,hu,h2⟩ := bump hc
    rw [pow_succ 3 n,pow_succ 3 (n+1)]
    rcases (show 3 ∣ b ∨ 3 ∣ c ∨ 3 ∣ u by omega) with h|h|h
    · exact ⟨d,by omega,by rw [hb,pow_succ];exact Nat.mul_dvd_mul_left _ h⟩
    · exact ⟨d+2*3^n,by omega,by rw [hc,pow_succ];exact Nat.mul_dvd_mul_left _ h⟩
    exact ⟨d+2*3^n+2*3^n,by omega,by rw [hu,pow_succ];exact Nat.mul_dvd_mul_left _ h⟩

end Synthesis.Force

namespace Synthesis.Force
variable {x k h d a y : ℕ}

def waitSteps (a k : ℕ) := 3^a*2*(k+1)

theorem wait_large (a k : ℕ) : k < waitSteps a k := by
  have hu := Nat.le_mul_of_pos_left (k+1) (by positivity : 0 < 3^a*2)
  exact hu

theorem wait_residue (a k : ℕ) : 2^waitSteps a k ≡ 1 [MOD 3^(a+1)] := by
  have hh := Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 3).pow_right (a+1))
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)] at hh
  rw [waitSteps,pow_mul]
  simpa using hh.pow (k+1)

end Synthesis.Force

namespace Synthesis.Force
variable {b : ℕ}

/-- Arbitrarily late powers of two in a prescribed ternary unit class. -/
theorem late_power (hb : b%3 ≠ 0) (h B : ℕ) :
    ∃ d ≥ B, 2^d ≡ b [MOD 3^h] := by
  obtain ⟨a,_,ha⟩ := power_for hb h
  obtain ⟨c,_,hc⟩ := power_for (by decide : 1%3 ≠ 0) h
  rw [mul_one] at hc
  have he := Nat.ModEq.add_right_cancel' 1
    ((Nat.modEq_zero_iff_dvd.mpr hc).trans (Nat.modEq_zero_iff_dvd.mpr ha).symm)
  let w := waitSteps h (a+B)
  have hw : a+B < w := wait_large h _
  let d := w+c-a
  refine ⟨d,by unfold d;omega,?_⟩
  have hh : 2^d ≡ b [MOD 3^(h+1)] := by
    apply Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Coprime 3 2).pow_left (h+1)).pow_right a)
    rw [← pow_add,show a+d=w+c by unfold d;omega,pow_add 2 w c]
    exact ((wait_residue h (a+B)).mul_right (2^c)).trans (by simpa only [one_mul] using he)
  exact hh.of_dvd (pow_dvd_pow 3 (Nat.le_succ h))

end Synthesis.Force


namespace PinExternal
variable {f : ℕ → ℕ} {c C n k : ℕ}

/-- Compatibility on every residue class of the indicated base. -/
def Respect (p : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ k x y : ℕ, x ≡ y [MOD p^k] → f x ≡ f y [MOD p^k]

/-- One point of ternary continuity. No prescribed input precision. -/
def AtThree (f : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ j : ℕ, ∃ k : ℕ, ∀ x, x ≡ c [MOD 3^k] → f x ≡ f c [MOD 3^j]

/-- An exact integral slope, first on every ternary unit displacement. -/
theorem ray (hd : Respect 2 f) (ht : AtThree f c) (hi : Function.Injective f)
    (hg : ∀ x, f x ≤ C * (x+1)) (hn : ¬ n ≡ c [MOD 3]) :
    ∃ q, 1 ≤ q ∧ q ≤ 2*C ∧ f n + c*q = f c + n*q := by
  let j := f n + c*(2*C) + f c + n*(2*C)
  obtain ⟨k,hk⟩ := ht j
  let l := k+j+1
  let b := c + 3^l*(n+1) - n
  have hbig : n ≤ c + 3^l*(n+1) := by
    have h : 1 ≤ 3^l := Nat.one_le_pow _ _ (by decide)
    have := Nat.mul_le_mul_right (n+1) h
    omega
  have hb : n + b ≡ c [MOD 3^l] := by
    rw [show n+b=c+3^l*(n+1) by unfold b; omega]
    exact Nat.add_mul_mod_self_left _ _ _
  have hu : b%3 ≠ 0 := by
    intro he
    have hh := hb.of_dvd (show 3 ∣ 3^l from dvd_pow_self _ (by unfold l; omega))
    apply hn
    exact (show n+b ≡ n [MOD 3] by
      simpa using (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero he)).add_left n).symm.trans hh
  obtain ⟨a,ha,ha'⟩ := Synthesis.Force.late_power hu l (f n+n+1)
  have hnear := (ha'.add_left n).trans hb
  have hm := hk _ (hnear.of_dvd (pow_dvd_pow _ (show k ≤ l by unfold l; omega)))
  have hx : f (n+2^a) ≡ f n [MOD 2^a] := hd a _ _ (by
    simp [Nat.ModEq])
  have hlarge : f n+n+1 < 2^a := lt_of_le_of_lt ha Nat.lt_two_pow_self
  have hle : f n ≤ f (n+2^a) := by
    by_contra! h
    have := hx.eq_of_lt_of_lt (by omega) (by omega)
    omega
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hle).mp hx.symm
  have he : f (n+2^a) = f n + 2^a*q := by omega
  have hq1 : 1 ≤ q := by
    by_contra! hz
    rw [show q=0 by omega, mul_zero, add_zero] at he
    have := hi he
    omega
  have hq2 : q ≤ 2*C := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^a by omega)
    calc
      _ ≤ f (n+2^a) := by omega
      _ ≤ C*(n+2^a+1) := hg _
      _ ≤ C*(2*2^a) := Nat.mul_le_mul_left C (by omega)
      _ = _ := by ring
  refine ⟨q,hq1,hq2,?_⟩
  have heq : f n + c*q ≡ f c + n*q [MOD 3^j] := by
    have hh := (hnear.of_dvd (pow_dvd_pow _ (show j ≤ l by unfold l; omega))).mul_right q
    rw [he] at hm
    exact ((hh.symm.add_left (f n)).trans (by
      rw [show f n + (n+2^a)*q = f n + 2^a*q + n*q by ring]
      exact hm.add_right _))
  have hp : j < 3^j := Nat.lt_pow_self (by decide)
  have hc := Nat.mul_le_mul_left c hq2
  have hn' := Nat.mul_le_mul_left n hq2
  apply heq.eq_of_lt_of_lt <;> unfold j at * <;> omega

/-- Lift from the two good ternary classes to every input. -/
theorem spread (hd : Respect 2 f) (ht : AtThree f c) (hi : Function.Injective f)
    (hg : ∀ x, f x ≤ C * (x+1)) (n : ℕ) :
    ∃ q, 1 ≤ q ∧ q ≤ 2*C ∧ f n + c*q = f c + n*q := by
  let k := f n + c*(2*C) + f c + n*(2*C)
  obtain ⟨m,hm,hu⟩ := Nat.chineseRemainder
    ((by decide : Nat.Coprime 2 3).pow_left k) n (c+1)
  have hn : ¬ m ≡ c [MOD 3] := by
    intro he
    have h := hu.symm.trans he
    unfold Nat.ModEq at h
    omega
  obtain ⟨q,hq,hb,he⟩ := ray hd ht hi hg hn
  refine ⟨q,hq,hb,?_⟩
  have hh : f n + c*q ≡ f c + n*q [MOD 2^k] := by
    apply ((hd k _ _ hm).symm.add_right _).trans
    rw [he]
    exact (hm.mul_right _).add_left _
  have hp : k < 2^k := Nat.lt_two_pow_self
  have hc := Nat.mul_le_mul_left c hb
  have hn' := Nat.mul_le_mul_left n hb
  apply hh.eq_of_lt_of_lt <;> unfold k at * <;> omega

/-- On the half-line a permutation cannot strictly expand any ray
from a single point while all other rays are noncontracting. -/
theorem fixed (hd : Respect 2 f) (ht : AtThree f c) (hb : Function.Bijective f)
    (hg : ∀ x, f x ≤ C * (x+1)) : f = id := by
  have hs (x : ℕ) :
      (x ≤ c → f x + c ≤ f c + x) ∧ (c ≤ x → f c + x ≤ f x + c) := by
    obtain ⟨q,hq,_,he⟩ := spread hd ht hb.1 hg x
    constructor <;> intro hx <;> nlinarith
  have hc := (hs 0).1 (Nat.zero_le _)
  have he (n : ℕ) : f n + c = f c + n := by
    generalize h : f n - f c + (f c - f n) = d
    induction d using Nat.strong_induction_on generalizing n with
    | h d ih =>
      obtain ⟨m,hm⟩ := hb.2 (f c+n-c)
      have hle := hs n
      by_contra hn
      have hlt : f m - f c + (f c - f m) < d := by omega
      have hmn := ih _ hlt m rfl
      have : m = n := by omega
      subst m
      omega
  obtain ⟨z,hz⟩ := hb.2 0
  have := he z
  funext n
  change f n = n
  have he' := he n
  omega

/-- Consequence for the combined Collatz clock, with the odd image parametrized
as 3*f(m)+2. -/
theorem branch (hd : Respect 2 f) (ht : AtThree f c) (hb : Function.Bijective f)
    (hg : ∀ x, f x ≤ C * (x+1)) (T : ℕ → ℕ)
    (he : ∀ m, T (2*m) = m) (ho : ∀ m, T (2*m+1) = 3*f m + 2) :
    T = Divergence.U := by
  rw [fixed hd ht hb hg] at ho
  funext n
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
  · rw [hm, ← two_mul, he, Divergence.U_of_even (by omega)]
    omega
  · rw [hm, ho, id_eq]
    have := Divergence.two_mul_U_of_odd (n := 2*m+1) (by omega)
    omega

/-- Small boxes have no nonzero mixed difference. -/
theorem small (h2 : Respect 2 f) (h3 : Respect 3 f) (i j x : ℕ)
    (h : ∀ y ≤ x + 2^i + 3^j, 2 * f y < 2^i * 3^j) :
    f (x+2^i+3^j) + f x = f (x+2^i) + f (x+3^j) := by
  have hd : x + 2^i ≡ x [MOD 2^i] := by simp [Nat.ModEq]
  have ht : x + 3^j ≡ x [MOD 3^j] := by simp [Nat.ModEq]
  have ha := h2 i _ _ (hd.add_right (3^j))
  have hb := h3 j _ _ (ht.add_right (2^i))
  rw [show x+3^j+2^i=x+2^i+3^j by omega] at hb
  have heq : f (x+2^i+3^j) + f x ≡ f (x+2^i) + f (x+3^j) [MOD 2^i * 3^j] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul
      (((by decide : Nat.Coprime 2 3).pow_left i).pow_right j)]
    exact ⟨by rw [Nat.add_comm (f (x+2^i))]; exact ha.add (h2 i _ _ hd).symm,
      hb.add (h3 j _ _ ht).symm⟩
  have hi : 0 < 2^i := by positivity
  have hj : 0 < 3^j := by positivity
  have h0 := h x (by omega)
  have h1 := h (x+2^i) (by omega)
  have h2' := h (x+3^j) (by omega)
  have h3' := h _ le_rfl
  exact heq.eq_of_lt_of_lt (by omega) (by omega)

/-- Comparable dyadic and ternary steps. Enlarge the shorter side and
move the lower corner back. All auxiliary corners start strictly earlier. -/
theorem box (h2 : Respect 2 f) (h3 : Respect 3 f) {N : ℕ}
    (hg : ∀ r ≥ N, ∀ y ≤ r, 72 * f y < r*r) (x i j : ℕ)
    (hi : N ≤ 2^i) (hj : N ≤ 3^j) (hl : 2^i ≤ 3*3^j) (hr : 3^j ≤ 3*2^i) :
    f (x+2^i+3^j) + f x = f (x+2^i) + f (x+3^j) := by
  induction x using Nat.strong_induction_on generalizing i j with
  | h x ih =>
    have hi' : 0 < 2^i := by positivity
    have hj' : 0 < 3^j := by positivity
    by_cases hab : 2^i ≤ 3^j
    · by_cases h : 2^i ≤ x
      · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
        rw [Nat.add_comm] at hz
        subst x
        have h0 := ih z (by omega) i j hi hj hl hr
        have h1 := ih z (by omega) (i+1) j (by rw [pow_succ]; omega) hj
          (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
        rw [pow_succ, show z+2^i*2=z+2^i+2^i by omega] at h1
        omega
      · apply small h2 h3
        intro y hy
        have hu := hg (6*2^i) (by omega) y (by omega)
        nlinarith only [hu, Nat.mul_le_mul_left (2^i) hab]
    · by_cases h : 2*3^j ≤ x
      · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
        rw [show 2*3^j+z=z+3^j+3^j by omega] at hz
        subst x
        have h0 := ih z (by omega) i j hi hj hl hr
        have h1 := ih (z+3^j) (by omega) i j hi hj hl hr
        have h2' := ih z (by omega) i (j+1) hi (by rw [pow_succ]; omega)
          (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
        rw [pow_succ, show z+2^i+3^j*3=z+3^j+3^j+2^i+3^j by omega,
          show z+3^j*3=z+3^j+3^j+3^j by omega] at h2'
        rw [show z+2^i+3^j=z+3^j+2^i by omega] at h0
        rw [show z+3^j+2^i+3^j=z+3^j+3^j+2^i by omega] at h1
        omega
      · apply small h2 h3
        intro y hy
        have hu := hg (6*3^j) (by omega) y (by omega)
        nlinarith only [hu, Nat.mul_le_mul_right (3^j) (le_of_not_ge hab)]

/-- A vanishing mixed difference at one pair of prime powers forces an integral affine map. -/
theorem straighten (h2 : Respect 2 f) (h3 : Respect 3 f) (i j : ℕ)
    (hz : ∀ x, f (x+2^i+3^j) + f x = f (x+2^i) + f (x+3^j)) :
    ∃ a : ℕ, ∀ x, f x = f 0 + a*x := by
  have step (x : ℕ) : f (x+2^i) + f 0 = f x + f (2^i) := by
    have row (t : ℕ) : f (3^j*t+2^i) + f 0 = f (3^j*t) + f (2^i) := by
      induction t with
      | zero => simp [Nat.add_comm]
      | succ t ih =>
        rw [Nat.mul_succ, Nat.add_right_comm (3^j*t)]
        have := hz (3^j*t)
        omega
    let k := f (x+2^i) + f 0 + f x + f (2^i)
    obtain ⟨y,hy,hd⟩ := Nat.chineseRemainder
      (((by decide : Nat.Coprime 2 3).pow_left k).pow_right j) x 0
    obtain ⟨t,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hd
    have eq : f (x+2^i) + f 0 ≡ f x + f (2^i) [MOD 2^k] := by
      apply ((h2 k _ _ (hy.add_right (2^i))).symm.add_right _).trans
      rw [row]
      exact (h2 k _ _ hy).add_right _
    have hp : k < 2^k := Nat.lt_two_pow_self
    apply eq.eq_of_lt_of_lt <;> unfold k at * <;> omega
  have grid (n : ℕ) : f (2^i*n) + f 0*n = f 0 + f (2^i)*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ]
      have := step (2^i*n)
      omega
  have le : f 0 ≤ f (2^i) := by
    by_contra! lt
    have := Nat.mul_le_mul_right (f 0+1) (show f (2^i)+1 ≤ f 0 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    have := grid (f 0+1)
    omega
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' le).mp
    (h2 i _ _ (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (2^i))).symm)
  refine ⟨a,fun x => ?_⟩
  let k := f x + f 0 + a*x
  obtain ⟨y,hd,hy⟩ := Nat.chineseRemainder
    (((by decide : Nat.Coprime 2 3).pow_left i).pow_right k) 0 x
  obtain ⟨n,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hd
  have line : f (2^i*n) = f 0 + a*(2^i*n) := by
    have h := grid n
    rw [show f (2^i) = f 0 + 2^i*a by omega, Nat.add_mul,
      show 2^i*a*n = a*(2^i*n) by ring] at h
    omega
  have eq : f x ≡ f 0 + a*x [MOD 3^k] := by
    apply (h3 k _ _ hy).symm.trans
    rw [line]
    exact (hy.mul_left a).add_left _
  have hp : k < 3^k := Nat.lt_pow_self (by decide)
  apply eq.eq_of_lt_of_lt <;> unfold k at * <;> omega

/-- A two-base growth test. The displayed uniform bound holds in particular
for every nonnegative f with f(x) = o(x²). No bijectivity is needed. -/
theorem affine (h2 : Respect 2 f) (h3 : Respect 3 f) {N : ℕ}
    (hg : ∀ r ≥ N, ∀ y ≤ r, 72 * f y < r*r) :
    ∃ a : ℕ, ∀ x, f x = f 0 + a*x := by
  let i := Nat.log 2 (N+1) + 1
  let j := Nat.log 3 (N+1) + 1
  have hi : N+1 < 2^i := Nat.lt_pow_succ_log_self (by decide) _
  have hj : N+1 < 3^j := Nat.lt_pow_succ_log_self (by decide) _
  have ha : 2^i ≤ (N+1)*2 := by
    unfold i
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by omega))
  have hb : 3^j ≤ (N+1)*3 := by
    unfold j
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by omega))
  exact straighten h2 h3 i j fun x =>
    box h2 h3 hg x i j (by omega) (by omega) (by omega) (by omega)

#check Respect
#check AtThree
#check ray
#check spread
#check fixed
#check branch
#check small
#check box
#check straighten
#check affine

#print axioms Respect
#print axioms AtThree
#print axioms ray
#print axioms spread
#print axioms fixed
#print axioms branch
#print axioms small
#print axioms box
#print axioms straighten
#print axioms affine

end PinExternal
