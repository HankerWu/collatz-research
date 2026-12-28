import FromLaps

/-! Four disjoint clean arcs. Each endpoint has a lower price forced by
    three-adic separation and an upper price from a recent small value.
    We choose between keeping all four arcs and dropping one. -/
namespace ArcsExternal
open Synthesis Divergence Review Finset Filter ClustersExternal LapsExternal
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

section
def Price (w r p q E : ℕ) : Prop :=
  27*w ≤ 10*max p q + E ∧ 17*r ≤ 10*min p q + E

def Frame (a b c d x y z w : ℕ) : Prop :=
  x ≤ a ∧ y ≤ a+b ∧ z ≤ a+b+c ∧ w ≤ a+b+c+d

def Roll (a b c d x y z w : ℕ) : Prop :=
  Frame a b c d x y z w ∨ Frame b c d a y z w x ∨
  Frame c d a b z w x y ∨ Frame d a b c w x y z

/-- Place the first end after the age reset at the front of a cyclic list. -/
theorem roll {P a b c d i : ℕ} (hp : 0 < P) (hi : i < P) (hs : a+b+c+d=P) :
    Roll a b c d ((a+i)%P) ((a+b+i)%P) ((a+b+c+i)%P) ((P+i)%P) := by
  have wrap {v : ℕ} (hv : P ≤ v) : v%P ≤ v-P := by
    rw [Nat.mod_eq_sub_mod hv]
    exact Nat.mod_le _ _
  rw [Nat.add_mod_left,Nat.mod_eq_of_lt hi]
  by_cases ha : P ≤ a+i
  · exact .inl ⟨(wrap ha).trans (by omega), (wrap (by omega)).trans (by omega),
      (wrap (by omega)).trans (by omega), by omega⟩
  by_cases hb : P ≤ a+b+i
  · exact .inr (.inl ⟨(wrap hb).trans (by omega), (wrap (by omega)).trans (by omega),
      by omega, (Nat.mod_lt _ hp).le.trans (by omega)⟩)
  by_cases hc : P ≤ a+b+c+i
  · exact .inr (.inr (.inl ⟨(wrap hc).trans (by omega), by omega,
      (Nat.mod_le _ _).trans (by omega), (Nat.mod_lt _ hp).le.trans (by omega)⟩))
  exact .inr (.inr (.inr ⟨by omega, (Nat.mod_le _ _).trans (by omega),
    (Nat.mod_le _ _).trans (by omega), (Nat.mod_lt _ hp).le.trans (by omega)⟩))

def Cheap (P E a b c d r s t u : ℕ) : Prop :=
  100*(r+s+t+u) ≤ 99*P+100000*E ∨ 100*(2*a+s+t+u) ≤ 99*P+100000*E ∨
  100*(r+2*b+t+u) ≤ 99*P+100000*E ∨ 100*(r+s+2*c+u) ≤ 99*P+100000*E ∨
  100*(r+s+t+2*d) ≤ 99*P+100000*E

variable {P E a b c d r s t u x y z w X Y Z W : ℕ}

theorem turn (h : Cheap P E b c d a s t u r) : Cheap P E a b c d r s t u := by
  unfold Cheap at *
  rcases h with h|h|h|h|h
  · exact .inl (by omega)
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (.inl (by omega))))
  · exact .inr (.inr (.inr (.inr (by omega))))
  exact .inr (.inl (by omega))

theorem swap_price (h : Price a r x y E) : Price a r y x E := by
  simpa only [Price,max_comm y x,min_comm y x] using h

theorem cap_price (h : Price a r x y E) (hx : x ≤ X) (hy : y ≤ Y) (hxy : X ≤ Y) :
    27*a ≤ 10*Y+E ∧ 17*r ≤ 10*X+E :=
  ⟨h.1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (max_le (hx.trans hxy) hy)) _),
   h.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((min_le_left _ _).trans hx)) _)⟩

/-- If the resets are in adjacent gaps, keep all prices or merge across the last gap. -/
theorem adjacent (hs : a+b+c+d=P)
    (h : Frame a b c d x y z w) (g : Frame b c d a Y Z W X)
    (h₀ : Price a r x X E) (h₁ : Price b s y Y E)
    (h₂ : Price c t z Z E) (h₃ : Price d u w W E) : Cheap P E a b c d r s t u := by
  obtain ⟨hx,hy,hz,hw⟩ := h
  obtain ⟨hY,hZ,hW,hX⟩ := g
  have hr := (cap_price h₀ hx hX (by omega)).2
  obtain ⟨hb,hs'⟩ := cap_price (swap_price h₁) hY hy (by omega)
  obtain ⟨hc,ht⟩ := cap_price (swap_price h₂) hZ hz (by omega)
  have hu := (cap_price (swap_price h₃) hW hw (by omega)).2
  by_cases low : 100*(r+s+t+u) ≤ 99*P+100000*E
  · exact .inl low
  refine .inr (.inr (.inr (.inr ?_)))
  linarith only [hs, hr, hs', ht, hu, hb, hc, low, Nat.zero_le P, Nat.zero_le E]

/-- Normalize the first column, leaving only the four choices of the second reset. -/
theorem fixed (hs : a+b+c+d=P)
    (h : Frame a b c d x y z w) (g : Roll a b c d X Y Z W)
    (h₀ : Price a r x X E) (h₁ : Price b s y Y E)
    (h₂ : Price c t z Z E) (h₃ : Price d u w W E) : Cheap P E a b c d r s t u := by
  rcases g with g|g|g|g
  · obtain ⟨hx,hy,hz,hw⟩ := h
    obtain ⟨hX,hY,hZ,hW⟩ := g
    obtain ⟨ha,hr⟩ := cap_price h₀ hx hX le_rfl
    obtain ⟨hb,hs'⟩ := cap_price h₁ hy hY le_rfl
    obtain ⟨hc,ht⟩ := cap_price h₂ hz hZ le_rfl
    have hu := (cap_price h₃ hw hW le_rfl).2
    left
    linarith only [hs, ha, hb, hc, hr, hs', ht, hu, Nat.zero_le P, Nat.zero_le E]
  · exact adjacent hs h g h₀ h₁ h₂ h₃
  · obtain ⟨hx,hy,hz,hw⟩ := h
    obtain ⟨hZ,hW,hX,hY⟩ := g
    obtain ⟨ha,hr⟩ := cap_price h₀ hx hX (by omega)
    have hs' := (cap_price h₁ hy hY (by omega)).2
    obtain ⟨hc,ht⟩ := cap_price (swap_price h₂) hZ hz (by omega)
    have hu := (cap_price (swap_price h₃) hW hw (by omega)).2
    left
    linarith only [hs, ha, hc, hr, hs', ht, hu, Nat.zero_le P, Nat.zero_le E]
  exact turn (turn (turn
    (adjacent (by omega) g h (swap_price h₃) (swap_price h₀) (swap_price h₁) (swap_price h₂))))

theorem cheap {P E a b c d r s t u i j : ℕ} (hp : 0 < P) (hi : i < P) (hj : j < P)
    (hs : a+b+c+d=P)
    (h₀ : Price a r ((a+i)%P) ((a+j)%P) E)
    (h₁ : Price b s ((a+b+i)%P) ((a+b+j)%P) E)
    (h₂ : Price c t ((a+b+c+i)%P) ((a+b+c+j)%P) E)
    (h₃ : Price d u ((P+i)%P) ((P+j)%P) E) :
    Cheap P E a b c d r s t u := by
  have g := roll hp hj hs
  have nextRoll {a b c d x y z w : ℕ} (q : Roll a b c d x y z w) :
      Roll b c d a y z w x := by
    unfold Roll at *
    tauto
  rcases roll hp hi hs with h|h|h|h
  · exact fixed hs h g h₀ h₁ h₂ h₃
  · exact turn (fixed (by omega) h (nextRoll g) h₁ h₂ h₃ h₀)
  · exact turn (turn (fixed (by omega) h (nextRoll (nextRoll g)) h₂ h₃ h₀ h₁))
  exact turn (turn (turn (fixed (by omega) h (nextRoll (nextRoll (nextRoll g))) h₃ h₀ h₁ h₂)))

end

/-- The two growth estimates must use the same circular reference point. -/
theorem epoch :
    ∀ᶠ P : ℕ in atTop, ∀ {x : ℕ}, Odd x → orbit x P = x →
      ∃ t < P, ∀ i : ℕ, 17*(orbit x i).log2 ≤ 10*((i+t)%P) + 64*(P.log2+1) ∧
        ∀ d : ℕ, 3^d ≤ orbit x i → 27*d ≤ 10*((i+t)%P) + 64*(P.log2+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (CollatzExternal.paradox_min_limit (w:=3) (by norm_num))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with P hP hp
  intro x ho he
  have h := LapsExternal.paradox ho hp he
  obtain ⟨b,hb,hmin⟩ := hN _ (hP.trans (S_lower ho P)) x h
  rw [odd_endpoint ho,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast] at hmin
  have hmin' : 2*U^[b] x < P^3 := by exact_mod_cast hmin
  let k := oddCount b x
  have hk : k ≤ P := (odd_mono x hb.le).trans (odd_endpoint ho P).le
  have low : orbit x k ≤ U^[b] x := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^b)
    rw [remaining_halves ho]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (raw_after ho b))
  let l := P.log2+1
  have tiny : orbit x k + 1 ≤ (2^3)^l := by
    rw [←pow_mul,Nat.mul_comm 3,pow_mul]
    exact (show orbit x k+1 ≤ P^3 by omega).trans (Nat.pow_le_pow_left Nat.lt_log2_self.le 3)
  have small : orbit x k + 1 ≤ 3^(2*l) := by
    calc
      _ ≤ (2^3)^l := tiny
      _ ≤ (3^2)^l := Nat.pow_le_pow_left (by decide) _
      _ = _ := (pow_mul _ _ _).symm
  refine ⟨(P-k)%P,Nat.mod_lt _ hp,?_⟩
  intro i
  rw [Nat.add_mod_mod]
  let a := (i+(P-k))%P
  have ha : orbit (orbit x k) a = orbit x i := by
    unfold a
    rw [(LagCountExternal.lap (orbit_return he k)).map_mod_nat,←orbit_add,
      show k+(i+(P-k)) = P+i by omega,orbit_add,he]
  have hv := Turn.odd_max (odd_orbit ho k) (le_refl a)
  rw [ha] at hv
  have he₃ : (3:ℕ)^17 ≤ 2^27 := by decide
  constructor
  · have h₁ : 2^(a+(orbit x i).log2) ≤ 3^a*(2^3)^l := by
      rw [pow_add]
      exact (Nat.mul_le_mul_left _ ((Nat.log2_self_le (odd_orbit ho i).pos.ne').trans
        (Nat.le_succ _))).trans (hv.trans (Nat.mul_le_mul_left _ tiny))
    have h₂ : (2:ℕ)^((a+(orbit x i).log2)*17) ≤ 2^(27*a+3*l*17) := by
      calc
        _ ≤ (3^a*(2^3)^l)^17 := by rw [pow_mul]; exact Nat.pow_le_pow_left h₁ _
        _ = (3^17)^a*2^(3*l*17) := by
          rw [mul_pow,←pow_mul 3 a,←pow_mul 3 17,Nat.mul_comm a 17,←pow_mul 2 3,←pow_mul]
        _ ≤ (2^27)^a*2^(3*l*17) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he₃ _)
        _ = _ := by rw [←pow_mul,←pow_add]
    have final := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₂
    change 17*(orbit x i).log2 ≤ 10*a+64*l
    omega
  intro d hd
  have h₁ : 2^a*3^d ≤ 3^a*3^(2*l) :=
    (Nat.mul_le_mul_left _ (hd.trans (Nat.le_succ _))).trans
      (hv.trans (Nat.mul_le_mul_left _ small))
  have h₂ : (3:ℕ)^(17*a+27*d) ≤ 3^(27*(a+2*l)) := by
    calc
      _ = (3^17)^a*(3^d)^27 := by rw [pow_add,pow_mul 3 17,←pow_mul 3 d,Nat.mul_comm d 27]
      _ ≤ (2^27)^a*(3^d)^27 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he₃ _)
      _ = (2^a*3^d)^27 := by rw [mul_pow,←pow_mul 2 27,←pow_mul 2 a,Nat.mul_comm a 27]
      _ ≤ (3^a*3^(2*l))^27 := Nat.pow_le_pow_left h₁ _
      _ = _ := by rw [←pow_add,←pow_mul,Nat.mul_comm _ 27]
  have final := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp h₂
  change 27*d ≤ 10*a+64*l
  omega

def Tile (x y a r e : ℕ) : Prop :=
  e ≤ a ∧ (∀ k ∈ Ico e a, mismatch x y k = 0) ∧ min x y ≤ 2^r

theorem single {x y a r e : ℕ} (h : Tile x y a r e) :
    Plan x y a 1 (2*e+r+2) := by
  let u (i : ℕ) := if i = 0 then 0 else if i = 1 then e else a
  have mu : Monotone u := by
    intro i j hij
    have := h.1
    unfold u
    split_ifs <;> omega
  refine ⟨2,u,fun _ => r,{0},rfl,rfl,mu,by simp,by simp,?_,?_,?_⟩
  · intro i hi hn
    have hne : i ≠ 0 := by simpa only [mem_singleton] using hn
    rw [show i = 1 by omega]
    exact h.2.1
  · intro i hi
    rw [mem_singleton.mp hi]
    exact Or.inr h.2.2
  · simp [u]

theorem skip {x y a r e b s f : ℕ} (h : Tile x y a r e)
    (h' : Tile (orbit x a) (orbit y a) b s f) :
    Plan x y (a+b) 1 (2*(a+f)+r+2) := by
  apply single (e:=a+f) (r:=r)
  refine ⟨Nat.add_le_add_left h'.1 a,?_,h.2.2⟩
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ k by omega)
  simpa only [mismatch,orbit_add] using h'.2.1 t (mem_Ico.mpr (by omega))

/-- The prices r,s,t,u are at the four right endpoints, so the price
    at the start of the first tile is u. Dropping a clean tail cancels
    its right price. Dropping the fourth one requires rotating the cut. -/
theorem arrange {x y P E a b c d r s t u e f g h : ℕ}
    (hx : orbit x P = x) (hy : orbit y P = y) (hs : a+b+c+d = P)
    (ha : Tile x y a u e)
    (hb : Tile (orbit x a) (orbit y a) b r f)
    (hc : Tile (orbit x (a+b)) (orbit y (a+b)) c s g)
    (hd : Tile (orbit x (a+b+c)) (orbit y (a+b+c)) d t h)
    (ht : Cheap P E a b c d r s t u) :
    ∃ i ≤ P, ∃ N ≤ 4, ∃ B, Plan (orbit x i) (orbit y i) P N B ∧
      100*B ≤ 99*P+100000*E+200*(e+f+g+h)+800 := by
  have ab := append_plan (single ha) (single hb)
  have c' : Tile (orbit (orbit x a) b) (orbit (orbit y a) b) c s g := by
    rwa [←orbit_add,←orbit_add]
  have d' : Tile (orbit (orbit x (a+b)) c) (orbit (orbit y (a+b)) c) d t h := by
    rwa [←orbit_add,←orbit_add]
  have a' : Tile (orbit (orbit x (a+b+c)) d) (orbit (orbit y (a+b+c)) d) a u e := by
    rwa [←orbit_add,←orbit_add,hs,hx,hy]
  have top {B N : ℕ} (hN : N ≤ 4) (p : Plan x y (a+b+c+d) N B) :
      ∃ i ≤ P, ∃ M ≤ 4, Plan (orbit x i) (orbit y i) P M B :=
    ⟨0,Nat.zero_le _,N,hN,by rwa [orbit_zero,orbit_zero,←hs]⟩
  rcases ht with h₀|h₀|h₀|h₀|h₀
  · obtain ⟨i,hi,N,hN,hp⟩ := top (by decide : 1+1+1+1 ≤ 4)
      (append_plan (append_plan ab (single hc)) (single hd))
    exact ⟨i,hi,N,hN,_,hp,by omega⟩
  · obtain ⟨i,hi,N,hN,hp⟩ := top (by decide : 1+1+1 ≤ 4)
      (append_plan (append_plan (skip ha hb) (single hc)) (single hd))
    exact ⟨i,hi,N,hN,_,hp,by omega⟩
  · have p := append_plan (single ha) (skip hb c')
    rw [←add_assoc a b c] at p
    obtain ⟨i,hi,N,hN,hp⟩ := top (by decide : 1+1+1 ≤ 4) (append_plan p (single hd))
    exact ⟨i,hi,N,hN,_,hp,by omega⟩
  · have p := append_plan ab (skip hc d')
    rw [←add_assoc (a+b) c d] at p
    obtain ⟨i,hi,N,hN,hp⟩ := top (by decide : 1+1+1 ≤ 4) p
    exact ⟨i,hi,N,hN,_,hp,by omega⟩
  have q := skip hd a'
  rw [add_assoc a b c,orbit_add x a,orbit_add y a] at q
  have p := append_plan (append_plan (single hb) (single c')) q
  rw [show b+c+(d+a) = P by omega] at p
  exact ⟨a,by omega,_,by decide,_,p,by omega⟩

/-- In each cell the initial e letters are free and the remaining
    letters agree pointwise. No clock or height is supplied. -/
def Cell (x y i w e : ℕ) : Prop :=
  e ≤ w ∧ ∀ k ∈ Ico (i+e) (i+w), mismatch x y k = 0

def fee (x y i : ℕ) :=
  min (orbit x i).log2 (orbit y i).log2 + 1

theorem to_tile {x y i w e : ℕ} (h : Cell x y i w e) :
    Tile (orbit x i) (orbit y i) w (fee x y i) e := by
  refine ⟨h.1,?_,?_⟩
  · intro k hk
    obtain ⟨hl,hr⟩ := mem_Ico.mp hk
    simpa only [mismatch,orbit_add] using h.2 (i+k) (mem_Ico.mpr (by omega))
  unfold fee
  rcases le_total (orbit x i).log2 (orbit y i).log2 with hl|hl
  · rw [min_eq_left hl]
    exact (min_le_left _ _).trans Nat.lt_log2_self.le
  rw [min_eq_right hl]
  exact (min_le_right _ _).trans Nat.lt_log2_self.le

/-- Cancel the power of two from the existing clean-block identity. -/
theorem endpoint {x y i w e : ℕ} (h : Cell x y i w e)
    (hn : orbit x (i+w) ≠ orbit y (i+w)) :
    3^(w-e) ≤ max (orbit x (i+w)) (orbit y (i+w)) := by
  have eq := ClustersExternal.clean (p:=0) (Nat.add_le_add_left h.1 i) le_rfl h.2
  simp only [ClustersExternal.gap,Nat.sub_self,pow_zero,one_mul,zero_add,mul_one,Nat.add_sub_add_left] at eq
  have div : 3^(w-e) ∣ Nat.dist (orbit x (i+w)) (orbit y (i+w)) := by
    refine (Nat.Coprime.pow _ (pace (orbit x (i+e)) (orbit y (i+e)) (w-e))
      (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left ?_
    rw [eq]
    exact dvd_mul_right _ _
  have hd : 0 < Nat.dist (orbit x (i+w)) (orbit y (i+w)) :=
    Nat.pos_of_ne_zero (fun h0 => hn (Nat.eq_of_dist_eq_zero h0))
  exact (Nat.le_of_dvd hd div).trans (by rw [Nat.dist_eq_max_sub_min]; exact Nat.sub_le ..)

/-- Four separated clean tails force a positive proportion of other
    positions, with no restrictions on either clock or the rotation. -/
theorem four :
    ∀ᶠ P : ℕ in atTop, ∀ {x y a b c d e f g h : ℕ},
      Odd x → Odd y → x ≠ y → orbit x P = x → orbit y P = y →
      a+b+c+d = P → Cell x y 0 a e → Cell x y a b f →
      Cell x y (a+b) c g → Cell x y (a+b+c) d h →
      P < 10000000*(e+f+g+h) := by
  have plans := (eventually_all_finset (range 5)).mpr
    (fun k _ => LapsExternal.necessary k 200 (by decide))
  filter_upwards [plans,epoch,eventually_ge_atTop 10000000000] with P hplans hep hlarge
  intro x y a b c d e f g h hx hy hne hr hs hw ha hb hc hd
  have hp : 0 < P := by omega
  obtain ⟨i,hi,hit⟩ := hep hx hr
  obtain ⟨j,hj,hjt⟩ := hep hy hs
  have apart (k : ℕ) (hk : k ≤ P) : orbit x k ≠ orbit y k := by
    intro he
    apply hne
    have := congrArg (fun z => orbit z (P-k)) he
    simpa only [←orbit_add,Nat.add_sub_of_le hk,hr,hs] using this
  let D := e+f+g+h
  let E := 64*(P.log2+1)+27*D+17
  have charge {k w z : ℕ} (hh : Cell x y k w z) (hl : k+w ≤ P) (hz : z ≤ D) :
      Price w (fee x y (k+w)) ((k+w+i)%P) ((k+w+j)%P) E := by
    have ht := endpoint hh (apart (k+w) hl)
    obtain ⟨h₁,hu⟩ := hit (k+w)
    obtain ⟨h₂,hv⟩ := hjt (k+w)
    unfold Price fee E
    constructor
    · have := hh.1
      rcases le_max_iff.mp ht with h'|h'
      · have := hu _ h'
        omega
      have := hv _ h'
      omega
    omega
  have h₀ := charge ha (by omega) (by unfold D; omega)
  rw [zero_add] at h₀
  have h₁ := charge hb (by omega) (by unfold D; omega)
  have h₂ := charge hc (by omega) (by unfold D; omega)
  have h₃ := charge hd hw.le (by unfold D; omega)
  rw [hw] at h₃
  have cost := cheap hp hi hj hw h₀ h₁ h₂ h₃
  have start : Tile x y a (fee x y P) e := by
    simpa only [fee,hr,hs,orbit_zero] using to_tile ha
  obtain ⟨k,hk,N,hN,B,hB,hcap⟩ := arrange hr hs hw start (to_tile hb) (to_tile hc) (to_tile hd) cost
  have force := hplans N (mem_range.mpr (by omega)) (odd_orbit hx k) (odd_orbit hy k)
    (apart k hk) (orbit_return hr k) (orbit_return hs k) hB
  have small := log_seed hp (show 0 < 100000000 by decide)
  rw [show Nat.log2 100000000 = 26 by decide] at small
  unfold E D at hcap
  omega

#check Price
#check Frame
#check Roll
#check roll
#check Cheap
#check turn
#check swap_price
#check cap_price
#check adjacent
#check fixed
#check cheap
#check epoch
#check Tile
#check single
#check skip
#check arrange
#check Cell
#check fee
#check to_tile
#check endpoint
#check four
#print axioms Price
#print axioms Frame
#print axioms Roll
#print axioms roll
#print axioms Cheap
#print axioms turn
#print axioms swap_price
#print axioms cap_price
#print axioms adjacent
#print axioms fixed
#print axioms cheap
#print axioms epoch
#print axioms Tile
#print axioms single
#print axioms skip
#print axioms arrange
#print axioms Cell
#print axioms fee
#print axioms to_tile
#print axioms endpoint
#print axioms four

end
end ArcsExternal
