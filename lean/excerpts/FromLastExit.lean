import FromColumnsAvg

namespace LastExitExternal
open Divergence Finset Synthesis Synthesis.Transfer Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

theorem twig_path {B y v k : ℕ} (hy : B < y)
    (hv : 3*v+1 = 2*(2^k*y)) :
    v%2 = 1 ∧ ∃ n : ℕ, 0 < n ∧ U^[n] v = y ∧
      ∀ t : ℕ, 0 < t → t < n → 2*B < U^[t] v ∧ U^[t] v % 2 = 0 := by
  have odd : v%2 = 1 := by omega
  have step : U v = 2^k*y := by
    rw [U_of_odd odd, hv, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  refine ⟨odd, k+1, Nat.succ_pos k, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, step, U_iter_two_pow_mul]
  · intro t ht hlt
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨j,hj⟩ : ∃ j : ℕ, k = t+(j+1) := ⟨k-(t+1), by omega⟩
      have split : 2^k*y = 2^t*(2*(2^j*y)) := by
        rw [hj, pow_add, pow_succ']
        ring
      have lower : y ≤ 2^j*y := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
      rw [Function.iterate_succ_apply, step, split, U_iter_two_pow_mul]
      omega

/-- Two odd units with a first odd step and a high even path to the exit. -/
theorem branches {B y : ℕ} (hy : B < y)
    (hu : 2*y ≤ 3*B+1) (hm : y%3 = 2) :
    ∃ V : Finset ℕ, #V = 2 ∧ ∀ v ∈ V, 2*B < v ∧ v ≤ 64*B+22 ∧
      v%3 ≠ 0 ∧ v%2 = 1 ∧ ∃ n : ℕ, 0 < n ∧ U^[n] v = y ∧
        ∀ t : ℕ, 0 < t → t < n → 2*B < U^[t] v ∧ U^[t] v % 2 = 0 := by
  -- The two usable exponents in {3,5,7} depend only on y modulo 9.
  have pick : ∃ v w i j : ℕ, v < w ∧ 2*B < v ∧ w ≤ 64*B+22 ∧
      v%3 ≠ 0 ∧ w%3 ≠ 0 ∧ 3*v+1 = 2*(2^i*y) ∧ 3*w+1 = 2*(2^j*y) := by
    obtain ⟨s,hs⟩ : ∃ s : ℕ, y = 3*s+2 := ⟨y/3, by omega⟩
    obtain ⟨d,hd⟩ : ∃ d : ℕ, s = 3*d ∨ s = 3*d+1 ∨ s = 3*d+2 :=
      ⟨s/3, by omega⟩
    rcases hd with hd | hd | hd
    · refine ⟨24*d+5, 384*d+85, 2, 6, ?_⟩
      norm_num
      omega
    · refine ⟨24*d+13, 96*d+53, 2, 4, ?_⟩
      norm_num
      omega
    · refine ⟨96*d+85, 384*d+341, 4, 6, ?_⟩
      norm_num
      omega
  obtain ⟨v,w,i,j,lt,lo,hi,hv,hw,sv,sw⟩ := pick
  refine ⟨{v,w}, card_pair lt.ne, ?_⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨lo, lt.le.trans hi, hv, twig_path hy sv⟩
  · exact ⟨lo.trans lt, hi, hw, twig_path hy sw⟩

variable {B x y v w : ℕ} {E : ℕ → Prop}

/-- All landings just above the cutoff with no later low visit. -/
def exits (E : ℕ → Prop) (B : ℕ) : Finset ℕ :=
  ((range (B+1)).image U).filter fun y => E y ∧ ∀ i : ℕ, B < U^[i] y

theorem window (hy : y ∈ exits E B) :
    B < y ∧ 2*y ≤ 3*B+1 ∧ y%3 = 2 := by
  obtain ⟨h,_,g⟩ := mem_filter.mp hy
  have low : B < y := g 0
  obtain ⟨x,hx,eq⟩ := mem_image.mp h
  replace hx := mem_range.mp hx
  rcases Nat.mod_two_eq_zero_or_one x with p|p
  · have := two_mul_U_of_even p
    omega
  have := two_mul_U_of_odd p
  omega

/-- First time after which the path stays high. The start may be arbitrarily low. -/
theorem through (hE : Section.Invariant E) (hx : x ≤ B) (ev : E v)
    (hi : ∀ i : ℕ, B < U^[i] v) {n : ℕ} (h : U^[n] x = v) :
    ∃ i : ℕ, ∃ y ∈ exits E B, U^[i] y = v := by
  let P (k : ℕ) := ∀ j : ℕ, B < U^[j] (U^[k] x)
  have hp : ∃ k, P k := ⟨n, by unfold P; rw [h]; exact hi⟩
  have hm := Nat.find_spec hp
  have hn : Nat.find hp ≤ n := Nat.find_min' hp (by unfold P; rw [h]; exact hi)
  have hmem : U^[Nat.find hp] x ∈ exits E B := by
    refine mem_filter.mpr ⟨?_,?_,hm⟩
    · cases hk : Nat.find hp with
      | zero =>
        rw [hk] at hm
        exact False.elim ((hm 0).not_ge hx)
      | succ k =>
        have p : U^[k] x ≤ B := by
          by_contra! hh
          apply Nat.find_min hp (show k < Nat.find hp by omega)
          rw [hk] at hm
          intro j
          cases j with
          | zero => exact hh
          | succ j =>
            rw [Function.iterate_succ_apply]
            unfold P at hm
            rw [Function.iterate_succ_apply' U k x] at hm
            exact hm j
        exact mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le p),
          (Function.iterate_succ_apply' U k x).symm⟩
    · rw [hE.iter, ← hE.iter n x, h]
      exact ev
  refine ⟨n-Nat.find hp,_,hmem,?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn,h]

/-- A visit to a second candidate must cross an exit in between. -/
theorem candidates (hE : Section.Invariant E) :
    ∃ W : Finset ℕ, #W = #(exits E B)*2 ∧
      (∀ v ∈ W, v ≤ 64*B+22 ∧ v%3 ≠ 0 ∧ 2*B < v ∧ v%2 = 1 ∧ E v ∧ ∀ i : ℕ, B < U^[i] v) ∧
      ∀ v ∈ W, ∀ w ∈ W, ∀ i : ℕ, 0 < i → U^[i] v = w →
        ∃ j < i, ∃ y ∈ exits E B, U^[j] y = w := by
  have get (z : ℕ) (hz : z ∈ exits E B) :=
    branches (window hz).1 (window hz).2.1 (window hz).2.2
  choose! V size path using get
  have below (z : ℕ) (hz : z ∈ exits E B) : z ≤ 2*B := by
    obtain ⟨_,a,_⟩ := window hz
    omega
  have dis : (↑(exits E B) : Set ℕ).PairwiseDisjoint V := by
    intro y hy z hz ne
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨_,_,_,_,n,hn,en,sn⟩ := path y hy v hv
    obtain ⟨_,_,_,_,m,hm,em,sm⟩ := path z hz v hw
    rcases lt_trichotomy n m with h | h | h
    · exact (sm n hn h).1.not_ge (en.le.trans (below y hy))
    · exact ne (en.symm.trans (by rw [h,em]))
    · exact (sn m hm h).1.not_ge (em.le.trans (below z hz))
  refine ⟨(exits E B).biUnion V,?_,?_,?_⟩
  · rw [card_biUnion dis, sum_congr rfl size, sum_const,smul_eq_mul]
  · intro v hv
    obtain ⟨y,hy,hv⟩ := mem_biUnion.mp hv
    obtain ⟨a,b,c,o,n,_,en,sn⟩ := path y hy v hv
    obtain ⟨_,ey,high⟩ := mem_filter.mp hy
    refine ⟨b,c,a,o,?_,?_⟩
    · rw [← hE.iter n v,en]
      exact ey
    intro i
    rcases lt_or_ge i n with t|t
    · by_cases ih : i = 0
      · rw [ih, Function.iterate_zero_apply]
        omega
      have := (sn i (by omega) t).1
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
    rw [add_comm,Function.iterate_add_apply,en]
    exact high j
  · intro v hv w hw i hi eq
    obtain ⟨y,hy,hv⟩ := mem_biUnion.mp hv
    obtain ⟨z,hz,hw⟩ := mem_biUnion.mp hw
    obtain ⟨_,_,_,_,n,hn,en,sn⟩ := path y hy v hv
    have odd := (path z hz w hw).2.2.2.1
    have t : n ≤ i := by
      by_contra! t
      have := (sn i hi t).2
      rw [eq] at this
      omega
    refine ⟨i-n,by omega,y,hy,?_⟩
    rw [← en,← Function.iterate_add_apply,Nat.sub_add_cancel t,eq]

/-- Many disjoint entire basins stay above the cutoff, including the paths
before their first visit to the chosen target. -/
theorem forest (hE : Section.Invariant E) :
    ∃ A : Finset ℕ, #(exits E B) ≤ #A ∧
      (∀ v ∈ A, v ≤ 64*B+22 ∧ v%3 ≠ 0 ∧ 2*B < v ∧ v%2 = 1) ∧
      (∀ v ∈ A, ∀ x : ℕ, (∃ n : ℕ, U^[n] x = v) → E x ∧ ∀ i : ℕ, B < U^[i] x) ∧
      ∀ v ∈ A, ∀ w ∈ A, ∀ i : ℕ, U^[i] v = w → v = w := by
  obtain ⟨W,hw,good,pass⟩ := candidates (B := B) hE
  let P (v i : ℕ) := ∃ y ∈ exits E B, U^[i] y = v
  let D := W.filter fun v => ∃ i, P v i
  have first (v : ℕ) (hv : v ∈ D) :
      ∃ y n : ℕ, y ∈ exits E B ∧ U^[n] y = v ∧ ∀ j < n, U^[j] y ∉ W := by
    obtain ⟨vw,p⟩ := mem_filter.mp hv
    obtain ⟨y,hy,eq⟩ := Nat.find_spec p
    refine ⟨y,Nat.find p,hy,eq,?_⟩
    intro j hj h
    obtain ⟨k,hk,hh⟩ := pass _ h v vw (Nat.find p-j) (by omega)
      (by rw [← Function.iterate_add_apply,Nat.sub_add_cancel hj.le,eq])
    exact Nat.find_min p (show k < Nat.find p by omega) hh
  choose! f n mf eq small using first
  have sz : #D ≤ #(exits E B) := by
    refine card_le_card_of_injOn f (fun v hv => mf v hv) ?_
    intro v hv w hw he
    have av := eq v hv
    have aw := eq w hw
    change f v = f w at he
    rw [he] at av
    rcases lt_trichotomy (n v) (n w) with h|h|h
    · have b := small w hw (n v) h
      rw [av] at b
      exact False.elim (b (mem_filter.mp hv).1)
    · rw [h] at av
      exact av.symm.trans aw
    · have b := small v hv (n w) h
      rw [he,aw] at b
      exact False.elim (b (mem_filter.mp hw).1)
  refine ⟨W \ D,?_,?_,?_,?_⟩
  · have := card_sdiff_add_card_eq_card (show D ⊆ W from filter_subset ..)
    omega
  · intro v hv
    have a := good v (mem_sdiff.mp hv).1
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩
  · intro v hv x hit
    obtain ⟨n,hn⟩ := hit
    obtain ⟨vw,nd⟩ := mem_sdiff.mp hv
    obtain ⟨_,_,_,_,ev,hi⟩ := good v vw
    refine ⟨by rw [← hE.iter n x,hn]; exact ev,?_⟩
    intro i
    rcases le_total n i with h|h
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [add_comm,Function.iterate_add_apply,hn]
      exact hi j
    by_contra! low
    apply nd
    exact mem_filter.mpr ⟨vw,through hE low ev hi (n := n-i)
      (by rw [← Function.iterate_add_apply,Nat.sub_add_cancel h,hn])⟩
  · intro v hv w hw i h
    by_cases t : i = 0
    · simpa [t] using h
    obtain ⟨vw,_⟩ := mem_sdiff.mp hv
    obtain ⟨ww,nd⟩ := mem_sdiff.mp hw
    obtain ⟨j,_,hj⟩ := pass v vw w ww i (by omega) h
    exact False.elim (nd (mem_filter.mpr ⟨ww,j,hj⟩))

/-- One absolute coefficient. The threshold for the source cutoff may depend on
the invariant set and the barrier. No density or mixing hypothesis is needed. -/
theorem mass :
    ∃ c : ℝ, 0 < c ∧ ∀ E : ℕ → Prop, Section.Invariant E → ∀ B : ℕ,
      ∀ᶠ X : ℕ in atTop, (#(exits E B) : ℝ) * (c * X) ≤
        ((64*B+22 : ℕ) : ℝ) * ∑ x ∈ range X, bit (E x ∧ ∀ i : ℕ, B < U^[i] x) := by
  obtain ⟨K,hK,law⟩ := ColumnsAvgExternal.linear
  let c := 1/(128*K)
  have hc : 0 < c := by unfold c; positivity
  have ck : 128*K*c < 3 := by
    unfold c
    rw [mul_one_div_cancel (by positivity : (128:ℝ)*K ≠ 0)]
    norm_num
  refine ⟨c,hc,?_⟩
  intro E hE B
  obtain ⟨A,sz,unit,high,sep⟩ := forest (B := B) hE
  have all : ∀ᶠ X : ℕ in atTop, ∀ v ∈ A, c*X ≤ v * ∑ x ∈ range X, basin v x :=
    (eventually_all_finset A).mpr fun v hv => law c ck v (unit v hv).2.1
  filter_upwards [all] with X rows
  have one (x : ℕ) :
      (∑ v ∈ A, basin v x) ≤ bit (E x ∧ ∀ i : ℕ, B < U^[i] x) := by
    by_cases hit : ∃ v ∈ A, ∃ j, U^[j] x = v
    · obtain ⟨v,hv,i,hi⟩ := hit
      rw [sum_eq_single_of_mem v hv]
      · have h := high v hv x ⟨i,hi⟩
        simp [basin,bit,h,show ∃ j, U^[j] x = v from ⟨i,hi⟩]
      intro w hw ne
      unfold basin bit
      apply ite_eq_right
      rintro ⟨j,hj⟩
      apply ne
      rcases le_total i j with lt|lt
      · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lt
        rw [add_comm,Function.iterate_add_apply,hi] at hj
        exact (sep v hv w hw t hj).symm
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lt
      rw [add_comm,Function.iterate_add_apply,hj] at hi
      exact sep w hw v hv t hi
    have z : ∀ v ∈ A, basin v x = 0 := fun v hv => ite_eq_right (fun h => hit ⟨v,hv,h⟩)
    rw [sum_eq_zero z]
    unfold bit
    split <;> norm_num
  calc
    _ ≤ (#A : ℝ) * (c * X) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (by positivity)
    _ = ∑ _ ∈ A, c*X := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ v ∈ A, ((64*B+22 : ℕ) : ℝ) * ∑ x ∈ range X, basin v x := by
      refine sum_le_sum fun v hv => (rows v hv).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (unit v hv).1) (sum_nonneg fun x _ => ?_))
      unfold basin bit
      split <;> norm_num
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => one x) (by positivity)

end

#check twig_path
#check branches
#check exits
#check window
#check through
#check candidates
#check forest
#check mass
#print axioms twig_path
#print axioms branches
#print axioms exits
#print axioms window
#print axioms through
#print axioms candidates
#print axioms forest
#print axioms mass
end LastExitExternal
