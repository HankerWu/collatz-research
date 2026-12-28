import FromSpan

/-! Near product coincidences at four distinct odd dates. -/
namespace QuartetExternal
open Divergence Synthesis Review Filter Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

section
open Matrix

/-- Absorb the small coefficients at the real place. The pure powers
    are handled by the existing 2,3-unit estimate. -/
theorem weighted {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {u : ι → ℕ}
    (hu : ∀ j, ∃ c a b : ℕ, c ≤ 2^n ∧ u j = c*2^a*3^b)
    (β : ι → ℚ) (i : ι) :
    formProduct ((1 : Matrix ι ι ℚ).updateRow i β) 1 (fun j _ => u j) 0 * u i ≤
      |∑ j, (β j:ℝ)*u j| * 2^(Fintype.card ι * n) := by
  choose c a b h using hu
  let v := fun j => 2^(a j)*3^(b j)
  have hv (j) : u j = c j * v j := by rw [(h j).2,mul_assoc]
  let γ := fun j => β j * c j
  let A := (1 : Matrix ι ι ℚ).updateRow i β
  let B := (1 : Matrix ι ι ℚ).updateRow i γ
  let f := fun j => ‖(A.mulVec (fun k => (u k:ℚ)) j:ℝ)‖
  let g := fun j => ‖(B.mulVec (fun k => (v k:ℚ)) j:ℝ)‖
  have ht (j) : f j * (if j = i then (c j:ℝ) else 1) = (c j:ℝ)*g j := by
    by_cases hj : j = i
    · subst j
      have he : A.mulVec (fun k => (u k:ℚ)) i = B.mulVec (fun k => (v k:ℚ)) i := by
        simp [A,B,mulVec_apply,dotProduct,row_apply,hv,γ,mul_assoc]
      simp [f,g,he,mul_comm]
    have hu' : A.mulVec (fun k => (u k:ℚ)) j = u j := by
      simp [A,mulVec_apply,dotProduct,row_apply,updateRow_ne hj,Matrix.one_apply,ite_mul]
    have hv' : B.mulVec (fun k => (v k:ℚ)) j = v j := by
      simp [B,mulVec_apply,dotProduct,row_apply,updateRow_ne hj,Matrix.one_apply,ite_mul]
    simp only [f,g,hu',hv']
    simp [hj,hv]
  have hi : (∏ j, f j) * (c i:ℝ) ≤ (∏ j, g j) * 2^(Fintype.card ι*n) := by
    have hh := prod_congr (s₁:=univ) rfl (fun j _ => ht j)
    rw [prod_mul_distrib,prod_ite_eq',ite_eq_left (mem_univ i),prod_mul_distrib,mul_comm
      (∏ j, (c j:ℝ))] at hh
    rw [hh]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun j _ => norm_nonneg _))
    calc
      _ ≤ ∏ _j : ι, (2:ℝ)^n := prod_le_prod₀ (fun _ _ => by positivity)
        (fun j _ => by exact_mod_cast (h j).1)
      _ = _ := by rw [prod_const,card_univ,←pow_mul,mul_comm n]
  have hp (p : ℕ) [Fact (Nat.Prime p)] :
      (∏ j, ‖(u j:ℚ_[p])‖) ≤ ∏ j, ‖(v j:ℚ_[p])‖ := by
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
    rw [hv,Nat.cast_mul,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      simpa using padic_factor (show p^0 ∣ c j by simp))
  have hvg (j) : Power23 (v j) := ⟨a j,b j,rfl⟩
  have h₀ := form_bound (fun j _ => v j) 0 hvg γ i
  have he : (∑ j, (γ j:ℝ)*v j) = ∑ j, (β j:ℝ)*u j := by
    simp [γ,hv,mul_assoc]
  rw [he] at h₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₀ (by positivity))
  unfold formProduct tripleProduct
  simp only [one_mulVec,Rat.cast_natCast]
  change (∏ j, f j) * _ * (u i:ℝ) ≤ (∏ j, g j) * _ * (v i:ℝ) * _
  rw [hv i,Nat.cast_mul]
  calc
    _ = (∏ j, f j) * (c i:ℝ) * ((∏ j, ‖(u j:ℚ_[2])‖) *
        ∏ j, ‖(u j:ℚ_[3])‖) * v i := by ring
    _ ≤ ((∏ j, g j) * 2^(Fintype.card ι*n)) * ((∏ j, ‖(v j:ℚ_[2])‖) *
        ∏ j, ‖(v j:ℚ_[3])‖) * v i := by
      have hg : 0 ≤ ∏ j, g j := prod_nonneg (fun _ _ => norm_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hi (mul_le_mul (hp 2) (hp 3) (by positivity) (by positivity))
          (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

/-- For each fixed rational row, its nonzero values on short products
    with small cofactors cannot be tiny compared with every coordinate.
    An exceptional subspace lets us remove a coordinate without changing
    the value of the row. -/
theorem linear {ι : Type} [Fintype ι] {H : ℕ} (hH : 0 < H) (β : ι → ℚ) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ι → ℕ, (∀ i, 0 < u i) → (∀ i, u i ≤ 2^(H*n)) →
      (∀ i, ∃ c a b : ℕ, c ≤ 2^n ∧ u i = c*2^a*3^b) →
      (∑ i, (β i:ℝ)*(u i:ℝ)) ≠ 0 →
      ∃ i, (u i:ℝ) < |∑ j, (β j:ℝ)*(u j:ℝ)| * 2^((Fintype.card ι+1)*n) := by
  classical
  suffices all : ∀ d : ℕ, ∀ {κ : Type} [Fintype κ], Fintype.card κ = d → ∀ γ : κ → ℚ,
      ∀ᶠ n : ℕ in atTop, ∀ u : κ → ℕ, (∀ i, 0 < u i) → (∀ i, u i ≤ 2^(H*n)) →
        (∀ i, ∃ c a b : ℕ, c ≤ 2^n ∧ u i = c*2^a*3^b) →
        (∑ i, (γ i:ℝ)*(u i:ℝ)) ≠ 0 →
        ∃ i, (u i:ℝ) < |∑ j, (γ j:ℝ)*(u j:ℝ)| * 2^((Fintype.card κ+1)*n) from
    all _ rfl β
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro κ _ hd γ
    by_cases hz : ∀ i, γ i = 0
    · exact Eventually.of_forall fun n u _ _ _ h => (h (by simp [hz])).elim
    obtain ⟨i,hi⟩ := not_forall.mp hz
    by_cases hdim : 2 ≤ Fintype.card κ
    case neg =>
      have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨i⟩
      obtain ⟨j,hj⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card κ = 1 by omega)
      have hs : (univ : Finset κ) = {i} := by
        ext k
        exact iff_of_true (mem_univ k) (mem_singleton.mpr ((hj k).trans (hj i).symm))
      have hγ : 0 < |(γ i:ℝ)| := abs_pos.mpr (by exact_mod_cast hi)
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_gt_atTop
        (1/|(γ i:ℝ)|)] with n hn
      intro u hu _ _ _
      refine ⟨i,?_⟩
      rw [hs,sum_singleton,abs_mul,abs_of_pos (show 0 < (u i:ℝ) from Nat.cast_pos.mpr (hu i)),mul_comm |(γ i:ℝ)|,
        mul_assoc]
      apply lt_mul_of_one_lt_right (Nat.cast_pos.mpr (hu i))
      rw [div_lt_iff₀ hγ,mul_comm] at hn
      exact hn.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (Nat.le_mul_of_pos_left n (Nat.succ_pos _))) hγ.le)
    have h1 : LinearIndependent ℚ (1 : Matrix κ κ ℚ).row :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr isUnit_one
    obtain ⟨W,hW,hw⟩ := rational_specialization CollatzExternal.concrete_rational
      hdim (changed_row hi) h1 (by positivity : (0:ℝ)<1/((H*4:ℕ):ℝ))
    have hexc : ∀ᶠ n : ℕ in atTop, ∀ V ∈ W, ∀ u : κ → ℕ,
          (∀ j, 0 < u j) → (∀ j, u j ≤ 2^(H*n)) →
          (∀ j, ∃ c a b : ℕ, c ≤ 2^n ∧ u j = c*2^a*3^b) →
          (∑ j, (γ j:ℝ)*(u j:ℝ)) ≠ 0 → (fun j => (u j:ℚ)) ∈ V →
          ∃ j, (u j:ℝ) < |∑ k, (γ k:ℝ)*(u k:ℝ)| * 2^((Fintype.card κ+1)*n) := by
      apply (eventually_all_finset _).mpr
      intro V hv
      obtain ⟨l,hl,he⟩ := kernel_coefficients V (hW V hv)
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hl
      change l j ≠ 0 at hj
      let S := univ.erase j
      let δ := fun k => γ k - γ j/l j*l k
      have hd' : Fintype.card (↥S) < Fintype.card κ := by
        rw [Fintype.card_coe,show S = univ.erase j by rfl,card_erase_of_mem (mem_univ j),card_univ]
        omega
      filter_upwards [ih _ (hd'.trans_eq hd) rfl (fun k : ↥S => δ k)] with n hn
      intro u hu hc hsmall hsum hv'
      let v := fun k : ↥S => u k
      have hh : (∑ k : ↥S, (δ k:ℝ)*(v k:ℝ)) = ∑ k, (γ k:ℝ)*(u k:ℝ) := by
        rw [sum_coe_sort S (fun k => (δ k:ℝ)*(u k:ℝ))]
        have hδ : δ j = 0 := by simp [δ,hj]
        have h₀ : ∑ k, (l k:ℝ)*(u k:ℝ) = 0 := by exact_mod_cast he _ hv'
        unfold S
        rw [←add_zero (∑ k ∈ univ.erase j, (δ k:ℝ)*(u k:ℝ)),
          ←show (δ j:ℝ)*(u j:ℝ) = 0 by rw [hδ]; simp,
          sum_erase_add _ _ (mem_univ j)]
        simp only [δ,Rat.cast_sub,Rat.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,h₀,
          mul_zero,sub_zero]
      obtain ⟨k,hk⟩ := hn v (fun k => hu k) (fun k => hc k) (fun k => hsmall k)
        (hh.trans_ne hsum)
      rw [hh] at hk
      exact ⟨k,hk.trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by omega))) (abs_nonneg _))⟩
    filter_upwards [hexc] with n hn
    intro u hu hc hsmall hsum
    let A := (1 : Matrix κ κ ℚ).updateRow i γ
    by_cases hp : formProduct A 1 (fun j _ => u j) 0 * 2^n ≤ 1
    · have hne : u ≠ 0 := fun h => (hu i).ne' (congrFun h i)
      have cap (j) : u j ≤ (2^n)^H := by rw [←pow_mul,mul_comm n]; exact hc j
      obtain ⟨V,hv,hm⟩ := hw u hne
        (scale_subspace hH hne cap (formProduct_nonneg A 1 (fun j _ => u j) 0) hp)
      exact hn V hv u hu hc hsmall hsum hm
    refine ⟨i,?_⟩
    have ht := mul_lt_mul_of_pos_right (lt_of_not_ge hp) (Nat.cast_pos (α:=ℝ) |>.mpr (hu i))
    rw [one_mul,mul_right_comm] at ht
    rw [add_mul,one_mul,pow_add,←mul_assoc]
    exact ht.trans_le (mul_le_mul_of_nonneg_right (weighted hsmall γ i) (by positivity))

/-- Select a coordinate in a comparable block. A common factor of two
    is removed before the finite subspace alternatives are invoked. -/
theorem block {H : ℕ} (hH : 0 < H) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : Finset (Fin 4)) (v : Fin 4 → ℤ),
      (∀ i, ∃ c a b : ℕ, c ≤ 2^n ∧ b ≤ H*n ∧ (v i).natAbs = c*2^a*3^b) →
      (∀ i ∈ s, 0 < (v i).natAbs) →
      (∀ i ∈ s, ∀ j ∈ s, (v i).natAbs ≤ (v j).natAbs * 2^(18*n)) →
      (∑ i ∈ s, v i) ≠ 0 →
      ∃ i ∈ s, (v i).natAbs ≤ (∑ j ∈ s, v j).natAbs * 2^(5*n) := by
  classical
  let B := 2*H+19
  have hb : 0 < B := by unfold B; omega
  let row := fun (s : Finset (Fin 4)) (σ : Fin 4 → Bool) (i : ↥s) =>
    if σ i then (1:ℚ) else -1
  have hall := eventually_all.mpr (fun s : Finset (Fin 4) =>
    eventually_all.mpr (fun σ : Fin 4 → Bool => linear hb (row s σ)))
  filter_upwards [hall] with n hn
  intro s v hv hp hc ht
  choose c a b h using hv
  obtain ⟨j,hj,hm⟩ := exists_min_image s a (nonempty_of_sum_ne_zero ht)
  let u := fun i : ↥s => c i * 2^(a i-a j) * 3^(b i)
  let D := 2^(a j)
  have hD : 0 < D := Nat.two_pow_pos _
  have fact (i : ↥s) : u i * D = (v i).natAbs := by
    unfold u D
    rw [(h i).2.2,mul_right_comm,mul_assoc _ (2^(a i-a j)),←pow_add,
      Nat.sub_add_cancel (hm i i.property)]
  have hpos (i : ↥s) : 0 < u i := Nat.pos_of_mul_pos_right ((fact i).trans_gt (hp i i.property))
  have hcap (i : ↥s) : u i ≤ 2^(B*n) := by
    let k : ↥s := ⟨j,hj⟩
    have hi : u i ≤ u k * 2^(18*n) := by
      apply Nat.le_of_mul_le_mul_right _ hD
      rw [fact,mul_right_comm,fact]
      exact hc i i.property k k.property
    have hk : u k ≤ 2^n * (2^2)^(H*n) := by
      simp only [u,k,Nat.sub_self,pow_zero,mul_one]
      exact Nat.mul_le_mul (h j).1 ((Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _).trans
        (Nat.pow_le_pow_right (by decide) (h j).2.1))
    refine hi.trans ((Nat.mul_le_mul_right _ hk).trans_eq ?_)
    rw [←pow_mul,←pow_add,←pow_add,show n+2*(H*n)+18*n=B*n by unfold B;ring]
  have hcoeff (i : ↥s) : ∃ c a b : ℕ, c ≤ 2^n ∧ u i = c*2^a*3^b :=
    ⟨c i,a i-a j,b i,(h i).1,rfl⟩
  let σ := fun i => decide (0 ≤ v i)
  let γ := row s σ
  have cast (x : ℤ) : (x.natAbs:ℝ) = |(x:ℝ)| := by
    rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have he : (∑ i : ↥s, (γ i:ℝ)*(u i:ℝ)) * (D:ℝ) = (((∑ j ∈ s, v j):ℤ):ℝ) := by
    rw [sum_mul,Int.cast_sum,←sum_coe_sort s (fun i => (v i:ℝ))]
    refine sum_congr rfl (fun i _ => ?_)
    rw [mul_assoc,←Nat.cast_mul,fact,cast]
    by_cases h₀ : 0 ≤ v i
    · simp [γ,row,σ,h₀,abs_of_nonneg (show (0:ℝ) ≤ v i by exact_mod_cast h₀)]
    simp [γ,row,σ,h₀,abs_of_neg (show (v i:ℝ) < 0 by exact_mod_cast lt_of_not_ge h₀)]
  have hne : (∑ i : ↥s, (γ i:ℝ)*(u i:ℝ)) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at he
    exact ht (by exact_mod_cast he.symm)
  obtain ⟨i,hi⟩ := hn s σ u hpos hcap hcoeff hne
  have hcard : Fintype.card (↥s) ≤ 4 := by
    rw [Fintype.card_coe]
    exact (card_le_univ s).trans (by simp)
  have hq := mul_le_mul_of_nonneg_right hi.le (Nat.cast_nonneg D : 0 ≤ (D:ℝ))
  refine ⟨i,i.property,?_⟩
  have hh : ((v i).natAbs:ℝ) ≤ ((∑ j ∈ s, v j).natAbs:ℝ) * 2^(5*n) := by
    rw [←fact i,Nat.cast_mul,cast,←he,abs_mul,abs_of_nonneg (Nat.cast_nonneg D : 0 ≤ (D:ℝ))]
    rw [mul_right_comm] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by omega))) (by positivity))
  exact_mod_cast hh

/-- No restriction on the powers of two. A gap between two consecutive
    size thresholds separates a nonempty block from the small remainder. -/
theorem peak {H : ℕ} (hH : 0 < H) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Fin 4 → ℤ,
      (∀ i, ∃ c a b : ℕ, c ≤ 2^n ∧ b ≤ H*n ∧ (v i).natAbs = c*2^a*3^b) →
      (∀ s : Finset (Fin 4), (∃ i ∈ s, v i ≠ 0) → (∑ i ∈ s, v i) ≠ 0) →
      ∀ i, (v i).natAbs ≤ (∑ j, v j).natAbs * 2^(30*n) := by
  classical
  filter_upwards [block hH,eventually_ge_atTop 3] with n hn hn'
  intro v hv hsum
  obtain ⟨p,_,hp⟩ := exists_max_image univ (fun i => (v i).natAbs) univ_nonempty
  let M := (v p).natAbs
  let B := 2^(6*n)
  have hb : 0 < B := Nat.two_pow_pos _
  let I := fun j : ℕ => univ.filter (fun i => M ≤ (v i).natAbs * B^j)
  have hi (i : Fin 4) (j : ℕ) : i ∈ I j ↔ M ≤ (v i).natAbs * B^j := by simp [I]
  have hmax (i : Fin 4) : (v i).natAbs ≤ M := hp i (mem_univ _)
  have hpm (j : ℕ) : p ∈ I j := (hi p j).mpr (Nat.le_mul_of_pos_right _ (by positivity))
  have stable : ∃ j ≤ 3, I j = I (j+1) := by
    by_contra! h
    have hcard (j : ℕ) (hj : j ≤ 4) : j+1 ≤ (I j).card := by
      induction j with
      | zero => exact card_pos.mpr ⟨p,hpm 0⟩
      | succ j ih =>
        have hs : I j ⊆ I (j+1) := by
          intro i hji
          apply (hi i (j+1)).mpr
          rw [pow_succ,←mul_assoc]
          exact ((hi i j).mp hji).trans (Nat.le_mul_of_pos_right _ hb)
        exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
          (card_lt_card (ssubset_of_subset_of_ne hs (h j (by omega)))))
    have hl := (hcard 4 le_rfl).trans (card_le_univ _)
    simp at hl
  intro z
  by_cases hm : M = 0
  · exact (hmax z).trans (hm.trans_le (Nat.zero_le _))
  obtain ⟨j,hj,he⟩ := stable
  let s := I j
  have hs : ∀ i ∈ s, 0 < (v i).natAbs := by
    intro i his
    exact Nat.pos_of_mul_pos_right ((Nat.pos_of_ne_zero hm).trans_le ((hi i j).mp his))
  have hwide : B^j ≤ 2^(18*n) := by
    refine (Nat.pow_le_pow_right hb hj).trans_eq ?_
    unfold B
    rw [←pow_mul,show 6*n*3 = 18*n by omega]
  have hc : ∀ i ∈ s, ∀ l ∈ s, (v i).natAbs ≤ (v l).natAbs * 2^(18*n) :=
    fun i _ l hl => (hmax i).trans (((hi l j).mp hl).trans (Nat.mul_le_mul_left _ hwide))
  have ht := hsum s ⟨p,hpm j,Int.natAbs_pos.mp (hs p (hpm j))⟩
  obtain ⟨i,his,hblock⟩ := hn s v hv hs hc ht
  let D := 2^(5*n)
  have hD : D*8 ≤ B := by
    change 2^(5*n)*2^3 ≤ 2^(6*n)
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have small (l) (hl : l ∈ sᶜ) : (v l).natAbs * (D*8) ≤ (v i).natAbs := by
    have hnot : l ∉ I (j+1) := he ▸ (mem_compl.mp hl : l ∉ I j)
    have hlt := (lt_of_not_ge (mt (hi l (j+1)).mpr hnot)).le.trans ((hi i j).mp his)
    rw [pow_succ',←mul_assoc] at hlt
    exact (Nat.mul_le_mul_left _ hD).trans
      (Nat.le_of_mul_le_mul_right hlt (by positivity))
  have hout : (∑ l ∈ sᶜ, v l).natAbs * (D*8) ≤ 4*(v i).natAbs := by
    refine (Nat.mul_le_mul_right _ (Int.natAbs_sum_le _ _)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum small).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp))
  have hsplit : (∑ l ∈ s, v l).natAbs ≤
      (∑ l, v l).natAbs + (∑ l ∈ sᶜ, v l).natAbs := by
    exact (show (∑ l ∈ s, v l) = (∑ l, v l) - ∑ l ∈ sᶜ, v l from
      eq_sub_of_add_eq (sum_add_sum_compl s v)) ▸ Int.natAbs_sub_le _ _
  have hmain : (v i).natAbs ≤ (∑ l, v l).natAbs * D * 2 := by
    change (v i).natAbs ≤ (∑ l ∈ s, v l).natAbs * D at hblock
    linarith only [hblock,Nat.mul_le_mul_right D hsplit,hout]
  refine (hmax z).trans (((hi i j).mp his).trans ?_)
  refine (Nat.mul_le_mul hmain hwide).trans ?_
  rw [mul_assoc,mul_assoc]
  apply Nat.mul_le_mul_left
  unfold D
  rw [←mul_assoc,←pow_succ,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end

theorem offset {x k i j : ℕ} (ho : Odd x)
    (hd : Nat.dist (S x i) (S x j) ≤ k) :
    ∃ (F : ℕ) (b : ℤ), 0 < F ∧ F ≤ 2^(6*k) ∧ b.natAbs ≤ 2^(6*k) ∧
      (b=0 ↔ i=j) ∧
      ((2:ℝ)^k*3^k*(orbit x i:ℝ) + b = (F:ℝ)*orbit x j) ∧
      F*2^S x i*3^j = (2^k*3^k)*2^S x j*3^i ∧
      (b≠0 → ∃ t:ℕ, Odd t ∧ b.natAbs*2^S x i = 2^(k+min (S x i) (S x j))*t) := by
  have ht : Nat.dist i j ≤ k := by
    unfold Nat.dist at *
    rcases le_total i j with hij|hij <;> have := (DriftExternal.elapsed ho hij).2 <;> omega
  obtain ⟨b,_,hF,hb,hz,ho',he⟩ := DriftExternal.exactMove (i:=i) (j:=j)
    (n:=3*k) ho (by omega)
  let u := k - (S x i - S x j)
  let v := k - (j-i)
  let D := 2^u * 3^v
  let A := 2^(S x i - S x j) * 3^(j-i)
  let F := 2^(S x j - S x i) * 3^(i-j)
  have hD : 0 < D := by unfold D; positivity
  have hD' : D ≤ 2^(3*k) := calc
    _ ≤ 2^u * (2^2)^v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ _ := by
      rw [←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold u v; omega)
  have cap {n : ℕ} (h : n ≤ 2^(3*k)) : D*n ≤ 2^(6*k) :=
    (Nat.mul_le_mul hD' h).trans_eq (by rw [←pow_add,show 3*k+3*k=6*k by omega])
  have hA : D*A = 2^k*3^k := by
    unfold D A
    rw [mul_mul_mul_comm,←pow_add,←pow_add]
    unfold u v
    unfold Nat.dist at hd ht
    rw [show k - (S x i - S x j) + (S x i - S x j) = k by omega,
      show k - (j-i) + (j-i) = k by omega]
  have hB : ((D:ℤ)*b).natAbs = D*b.natAbs := by simp [Int.natAbs_mul]
  refine ⟨D*F,(D:ℤ)*b,Nat.mul_pos hD (by unfold F; positivity),cap hF,
    hB.trans_le (cap hb),by simp [hD.ne',hz],?_,?_,?_⟩
  · have hh : (A:ℝ)*orbit x i + b = (F:ℝ)*orbit x j := by
      unfold A F
      push_cast
      exact he
    have ha : (2:ℝ)^k*3^k = (D:ℝ)*A := by exact_mod_cast hA.symm
    rw [ha,Nat.cast_mul D F,Int.cast_mul,Int.cast_natCast]
    linear_combination (D:ℝ)*hh
  · have hf : F*2^S x i*3^j = A*2^S x j*3^i := by
      unfold F A
      rw [mul_assoc,mul_mul_mul_comm,←pow_add,←pow_add]
      conv_rhs => rw [mul_assoc,mul_mul_mul_comm,←pow_add,←pow_add]
      rw [show S x j-S x i+S x i = S x i-S x j+S x j by omega,
        show i-j+j=j-i+i by omega]
    rw [← hA, mul_assoc D F, mul_assoc D A, mul_assoc D, mul_assoc D, hf]
  intro hn
  have hb' := ho' (fun h => hn (by rw [h,mul_zero]))
  refine ⟨3^v*b.natAbs, ((by decide : Odd (3:ℕ)).pow).mul hb',?_⟩
  rw [hB,show k + min (S x i) (S x j) = u + S x i by
    unfold u; unfold Nat.dist at hd; omega,pow_add]
  unfold D
  ring

theorem affine {x k : ℕ} {u : ℝ} {p q : Fin 4 → ℕ}
    (ho : Odd x) (hk : 1 ≤ k) (hu : 1 ≤ u)
    (hp : p 0+p 3=p 1+p 2) (hp' : S x (p 0)+S x (p 3)=S x (p 1)+S x (p 2))
    (hq : q 0+q 3=q 1+q 2) (hq' : S x (q 0)+S x (q 3)=S x (q 1)+S x (q 2))
    (hc : ∀ i, Nat.dist (S x (p i)) (S x (q i)) ≤ k)
    (hd : |(orbit x (p 1):ℝ)*orbit x (p 2)-(orbit x (p 0):ℝ)*orbit x (p 3)| ≤ u)
    (he : |(orbit x (q 1):ℝ)*orbit x (q 2)-(orbit x (q 0):ℝ)*orbit x (q 3)| ≤ u) :
    ∃ b : Fin 4 → ℤ, (∀ i, (b i).natAbs ≤ 2^(6*k)) ∧ (∀ i, b i=0 ↔ p i=q i) ∧
      (∀ i, b i ≠ 0 → ∃ t : ℕ, Odd t ∧ (b i).natAbs*2^S x (p i) =
        2^(k+min (S x (p i)) (S x (q i)))*t) ∧
      |∑ i, (b i:ℝ)*orbit x (p i.rev)| ≤ (2:ℝ)^(14*k)*u := by
  choose F a h using fun i => offset ho (hc i)
  have hab (i) := (h i).2.2.1
  have price (i) := (h i).2.2.2.2.2.1
  have pair (i j) : F i * F j * 2^(S x (p i) + S x (p j)) * 3^(q i+q j) =
      (2^k*3^k)^2 * 2^(S x (q i) + S x (q j)) * 3^(p i+p j) := by
    simp only [pow_add]
    calc
      _ = (F i * 2^S x (p i) * 3^q i) * (F j * 2^S x (p j) * 3^q j) := by ring
      _ = _ := by rw [price,price]; ring
  have hpair : F 0 * F 3 = F 1 * F 2 := by
    have hh := pair 0 3
    rw [hp,hp',hq,hq'] at hh
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^(S x (p 1)+S x (p 2)))
      (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3^(q 1+q 2)) (hh.trans (pair 1 2).symm))
  let b (i : Fin 4) := if i=0 ∨ i=3 then a i else -a i
  have same (i) : (b i).natAbs = (a i).natAbs := by unfold b; split <;> simp
  have zero (i) : b i=0 ↔ a i=0 := by unfold b; split <;> simp
  refine ⟨b,fun i => (same i).trans_le (hab i),fun i => (zero i).trans (h i).2.2.2.1,?_,?_⟩
  · intro i hn
    rw [same]
    exact (h i).2.2.2.2.2.2 (mt (zero i).mpr hn)
  let A : ℝ := 2^k*3^k
  let W : ℝ := 2^(6*k)
  let y (i : Fin 4) : ℝ := orbit x (p i)
  let z (i : Fin 4) : ℝ := orbit x (q i)
  let L := ∑ i, (b i:ℝ)*orbit x (p i.rev)
  have product (i j) : (A*y i+(a i:ℝ))*(A*y j+(a j:ℝ)) =
      ((F i:ℝ)*F j)*(z i*z j) := by
    have ht (i) : A*y i+(a i:ℝ) = (F i:ℝ)*z i := (h i).2.2.2.2.1
    rw [ht,ht,mul_mul_mul_comm]
  have identity : A*L =
      (A*A*(y 1*y 2-y 0*y 3)+(a 1:ℝ)*a 2) -
      ((F 1:ℝ)*F 2*(z 1*z 2-z 0*z 3)+(a 0:ℝ)*a 3) := by
    have h₀ := product 0 3
    have h₁ := product 1 2
    rw [show (F 0:ℝ)*F 3 = (F 1:ℝ)*F 2 by exact_mod_cast hpair] at h₀
    have hl : L = (a 0:ℝ)*y 3+(-(a 1:ℝ))*y 2+(-(a 2:ℝ))*y 1+(a 3:ℝ)*y 0 := by
      unfold L
      rw [Fin.sum_univ_four]
      norm_num [b,y,show (0:Fin 4).rev=3 by decide,show (1:Fin 4).rev=2 by decide,
        show (2:Fin 4).rev=1 by decide,show (3:Fin 4).rev=0 by decide]
    rw [hl]
    linarith only [h₀,h₁]
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by norm_num))
  have hA' : |A| ≤ W := by
    rw [abs_of_pos (by unfold A; positivity : 0 < A)]
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (show (3:ℝ) ≤ 2^2 by norm_num) k)
      (by positivity : (0:ℝ) ≤ 2^k)).trans ?_
    rw [← pow_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (show k+2*k ≤ 6*k by omega)
  have hF (i) : |(F i:ℝ)| ≤ W := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    unfold W
    exact_mod_cast (h i).2.1
  have ha (i) : |(a i:ℝ)| ≤ W := DriftExternal.realBound (hab i)
  have prod {B C : ℝ} (hB : |B| ≤ W) (hC : |C| ≤ W) : |B*C| ≤ W^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hB hC (abs_nonneg _) (by unfold W; positivity)
  have quad {B C : ℝ} (hB : |B| ≤ W^2) (hC : |C| ≤ u) : |B*C| ≤ W^2*u := by
    rw [abs_mul]
    exact mul_le_mul hB hC (abs_nonneg _) (sq_nonneg _)
  have pad : W^2 ≤ W^2*u := le_mul_of_one_le_right (sq_nonneg _) hu
  calc
    |L| ≤ A*|L| := le_mul_of_one_le_left (abs_nonneg _) hA
    _ = |A*L| := by rw [abs_mul,abs_of_pos (by linarith : 0 < A)]
    _ ≤ 4*(W^2*u) := by
      rw [identity]
      refine (abs_sub _ _).trans ((add_le_add
        ((abs_add_le _ _).trans (add_le_add (quad (prod hA' hA') hd) ((prod (ha 1) (ha 2)).trans pad)))
        ((abs_add_le _ _).trans (add_le_add (quad (prod (hF 1) (hF 2)) he)
          ((prod (ha 0) (ha 3)).trans pad)))).trans_eq (by ring))
    _ ≤ _ := by
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      unfold W
      rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Strictly increasing exact powers of two prevent cancellation on
    every nonempty support, independently of all the signs. -/
theorem uncancel {v : Fin 4 → ℤ} {s : Fin 4 → ℕ} (hs : StrictMono s)
    (hv : ∀ i, v i ≠ 0 → ∃ t : ℕ, Odd t ∧ (v i).natAbs = 2^s i*t)
    (I : Finset (Fin 4)) (h : ∃ i ∈ I, v i ≠ 0) : ∑ i ∈ I, v i ≠ 0 := by
  let J := I.filter (fun i => v i ≠ 0)
  obtain ⟨j,hj,hj'⟩ := h
  have hJ : J.Nonempty := ⟨j,mem_filter.mpr ⟨hj,hj'⟩⟩
  let i := J.min' hJ
  obtain ⟨hi,hi'⟩ := mem_filter.mp (show i ∈ J from J.min'_mem hJ)
  obtain ⟨t,ht,he⟩ := hv i hi'
  have hd : (2:ℤ)^(s i+1) ∣ ∑ l ∈ I.erase i, v l := by
    refine Finset.dvd_sum fun l hl => ?_
    obtain ⟨hne,hI⟩ := mem_erase.mp hl
    by_cases hz : v l = 0
    · rw [hz]; exact dvd_zero _
    have hil : i ≤ l := J.min'_le _ (mem_filter.mpr ⟨hI,hz⟩)
    obtain ⟨u,_,hu⟩ := hv l hz
    have hd' : 2^(s i+1) ∣ (v l).natAbs := by
      rw [hu]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (hs (lt_of_le_of_ne hil hne.symm))) _
    exact_mod_cast (Int.natCast_dvd.mpr hd')
  intro hzero
  rw [← sum_erase_add _ v hi] at hzero
  have hb : (2:ℤ)^(s i+1) ∣ v i := by
    rw [eq_neg_of_add_eq_zero_right hzero]
    exact dvd_neg.mpr hd
  have hg : 2^(s i+1) ∣ (v i).natAbs := by
    apply Int.natCast_dvd.mp
    exact_mod_cast hb
  rw [pow_succ,he] at hg
  exact (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr
    (Nat.dvd_of_mul_dvd_mul_left (by positivity) hg))

/-- Transfer a small sum from actual values to pure main terms. Here
    M is taken over the actual terms, including their coefficients. -/
theorem transfer {y z : Fin 4 → ℝ} {m L P U K : ℝ}
    (hm : 0 < m) (hl : 0 ≤ L) (hP : 1 ≤ P) (hU : 1 ≤ U) (hK : 0 < K)
    (hsize : 16*P*(L+U) ≤ m)
    (herr : ∀ i, m*|z i-y i| ≤ L*|y i|)
    (hs : |∑ i, y i| ≤ U*K) (hpeak : ∀ i, |z i| ≤ |∑ j, z j| * P)
    (hlarge : ∃ i, m*K ≤ |y i|) : False := by
  obtain ⟨j,hj⟩ := hlarge
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => |y i|) univ_nonempty
  let M := |y i|
  have hmax (t) : |y t| ≤ M := hi t (mem_univ _)
  have hM : m*K ≤ M := hj.trans (hmax j)
  have hM₀ : 0 < M := (mul_pos hm hK).trans_le hM
  have hp : 0<P := by linarith
  have hu : 0<U := by linarith
  have ha (t) : m*|z t-y t| ≤ L*M :=
    (herr t).trans (mul_le_mul_of_nonneg_left (hmax t) hl)
  have hb : m*|∑ t, (z t-y t)| ≤ 4*(L*M) := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hm.le).trans ?_
    rw [Finset.mul_sum]
    simpa using sum_le_sum (s:=univ) (fun t _ => ha t)
  have hc : m*|∑ t, z t| ≤ U*M+4*(L*M) := by
    rw [sum_sub_distrib] at hb
    have ht := mul_le_mul_of_nonneg_left
      (abs_sub_abs_le_abs_sub (∑ t, z t) (∑ t, y t)) hm.le
    linarith only [hb,ht,mul_le_mul_of_nonneg_left hs hm.le,
      mul_le_mul_of_nonneg_left hM hu.le]
  have hd : m*M ≤ L*M+P*(U*M+4*(L*M)) := by
    have ht := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (y i) (z i)) hm.le
    rw [abs_sub_comm (y i)] at ht
    change m*(M-|z i|) ≤ _ at ht
    linarith only [ht,ha i,mul_le_mul_of_nonneg_left (hpeak i) hm.le,
      mul_le_mul_of_nonneg_left hc hp.le]
  linarith only [hd,mul_le_mul_of_nonneg_right hsize hM₀.le,
    mul_le_mul_of_nonneg_right hP (mul_nonneg hl hM₀.le),
    mul_nonneg hp.le (mul_nonneg hl hM₀.le), mul_pos hp (mul_pos hu hM₀)]

/-- Replace one orbit value by its main term. The clock that clears
    the denominator is the complementary clock of the reflected site. -/
theorem reflected {x m a i j l L : ℕ} (h : a ≤ j) (hlen : j-a ≤ L)
    (hS : S x l + S x a = S x i + S x j)
    (hf : ∀ t, a ≤ t → t ≤ j → m ≤ orbit x t) (b : ℤ) :
    (m:ℝ)*|((b*2^S x i*3^(j-a) : ℤ):ℝ)*orbit x a -
      (2:ℝ)^S x l*((b:ℝ)*orbit x j)| ≤
       L*|(2:ℝ)^S x l*((b:ℝ)*orbit x j)| := by
  let d := j-a
  have he : orbit (orbit x a) d = orbit x j := by
    rw [←orbit_add,show a+d=j by unfold d; omega]
  have ht : S x l = S x i + S (orbit x a) d := by
    have := S_add x a d
    rw [show a+d=j by unfold d; omega] at this
    omega
  have hf' (t) (ht : t < d) : m ≤ orbit (orbit x a) t := by
    rw [←orbit_add]
    exact hf _ (by omega) (by unfold d at ht; omega)
  have hc := Turn.carry_floor hf'
  unfold Turn.amount at hc
  have hh := aggregate_identity (orbit x a) d
  rw [he] at hc hh
  let Y := (2:ℝ)^S (orbit x a) d * orbit x j
  have hs : Y = 3^d*(orbit x a:ℝ)+C (orbit x a) d := by unfold Y; exact_mod_cast hh
  have hb : (m:ℝ)*C (orbit x a) d ≤ L*Y := by
    unfold Y
    exact_mod_cast (show m*C (orbit x a) d ≤ L*(2^S (orbit x a) d * orbit x j) by
      have hl : d ≤ L := hlen
      linarith only [hc,Nat.zero_le (m*C (orbit x a) d),
        Nat.mul_le_mul_right (2^S (orbit x a) d * orbit x j) hl])
  let R := (b:ℝ)*2^S x i
  have hR : (2:ℝ)^S x l*((b:ℝ)*orbit x j) = R*Y := by
    rw [ht,pow_add]
    unfold R Y
    ring
  rw [hR]
  have e : ((b*2^S x i*3^(j-a) : ℤ):ℝ)*orbit x a - R*Y =
      R*(-(C (orbit x a) d:ℝ)) := by
    rw [hs]
    unfold R d
    push_cast
    ring
  rw [e,abs_mul,abs_neg,abs_of_nonneg (show (0:ℝ) ≤ C (orbit x a) d by positivity),abs_mul R Y,
    abs_of_nonneg (show 0 ≤ Y by unfold Y; positivity)]
  linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg R)]

/-- The actual orbit terms need not have controlled heights. After
    reflection, their pure terms have strictly ordered two-adic orders. -/
theorem force {x k m r : ℕ} {p q : Fin 4 → ℕ} {b : Fin 4 → ℤ} {u : ℝ}
    (ho : Odd x) (hp : StrictMono p) (hq : StrictMono q)
    (hsp : S x (p 0)+S x (p 3)=S x (p 1)+S x (p 2))
    (hlen : p 3 - p 0 ≤ r*k) (hf : ∀ t, p 0 ≤ t → t ≤ p 3 → m ≤ orbit x t)
    (hb : ∀ i, (b i).natAbs ≤ 2^(6*k)) (hz : ∀ i, b i=0 ↔ p i=q i)
    (hv : ∀ i, b i≠0 → ∃ t:ℕ, Odd t ∧ (b i).natAbs*2^S x (p i) =
      2^(k+min (S x (p i)) (S x (q i)))*t)
    (hs : |∑ i,(b i:ℝ)*orbit x (p i.rev)| ≤ (2:ℝ)^(14*k)*u)
    (hm : 0 < m) (hu : 1 ≤ (2:ℝ)^(14*k)*u)
    (hsize : 16*(2:ℝ)^(30*(6*k))*((r*k:ℕ)+(2:ℝ)^(14*k)*u) ≤ m)
    (hpeak : ∀ v : Fin 4 → ℤ,
      (∀ i, ∃ c a b : ℕ, c≤2^(6*k) ∧ b≤r*(6*k) ∧ (v i).natAbs=c*2^a*3^b) →
      (∀ I : Finset (Fin 4), (∃ i ∈ I, v i ≠ 0) → ∑ i ∈ I, v i ≠ 0) →
      ∀ i, (v i).natAbs ≤ (∑ j,v j).natAbs*2^(30*(6*k))) : p=q := by
  let d := fun i : Fin 4 => p i.rev - p 0
  let e := fun i : Fin 4 => k+min (S x (p i)) (S x (q i))
  let v := fun i : Fin 4 => b i*(2:ℤ)^S x (p i)*3^d i
  have bot (i : Fin 4) : p 0 ≤ p i := hp.monotone (by omega)
  have top (i : Fin 4) : p i ≤ p 3 := hp.monotone (by omega)
  have short (i : Fin 4) : d i ≤ r*k := by
    have := top i.rev
    unfold d
    omega
  have he : StrictMono e := by
    intro i j hij
    have := MarginExternal.clock_strict ho (hp hij)
    have := MarginExternal.clock_strict ho (hq hij)
    unfold e
    omega
  have eq (i) : (v i).natAbs=(b i).natAbs*2^S x (p i)*3^d i := by
    simp [v,Int.natAbs_mul,Int.natAbs_pow]
  have val (i) (h : v i ≠ 0) : ∃ t : ℕ, Odd t ∧ (v i).natAbs = 2^e i*t := by
    have h' : b i≠0 := fun h₀ => h (by simp [v,h₀])
    obtain ⟨t,ht,hc⟩ := hv i h'
    exact ⟨t*3^d i,ht.mul ((show Odd (3:ℕ) by decide).pow), by rw [eq,hc,mul_assoc]⟩
  have hv' := hpeak v (fun i =>
    ⟨(b i).natAbs,_,d i,hb i,(short i).trans (Nat.mul_le_mul_left r (by omega)),eq i⟩)
    (uncancel he val)
  let K := (2:ℝ)^S x (p 3)
  let y := fun i : Fin 4 => K*((b i:ℝ)*orbit x (p i.rev))
  let z := fun i : Fin 4 => (v i:ℝ)*orbit x (p 0)
  have ht (i : Fin 4) : (m:ℝ)*|z i-y i| ≤ (r*k:ℕ)*|y i| := by
    have hpair : S x (p 3)+S x (p 0)=S x (p i)+S x (p i.rev) := by
      fin_cases i
      · exact Nat.add_comm _ _
      · exact (Nat.add_comm _ _).trans hsp
      · exact (Nat.add_comm _ _).trans (hsp.trans (Nat.add_comm _ _))
      · rfl
    exact reflected (bot _) (short i) hpair (fun t ha hj => hf t ha (hj.trans (top _))) (b i)
  have hsum : |∑ i, y i| ≤ (2:ℝ)^(14*k)*u*K := by
    unfold y
    rw [←Finset.mul_sum,abs_mul,abs_of_pos (show 0<K by unfold K; positivity),mul_comm K]
    exact mul_le_mul_of_nonneg_right hs (by unfold K; positivity)
  have hpeak' (i) : |z i| ≤ |∑ j, z j| * (2:ℝ)^(30*(6*k)) := by
    have h : ((v i).natAbs:ℝ) ≤ ((∑ j,v j).natAbs:ℝ)*2^(30*(6*k)) := by exact_mod_cast hv' i
    rw [Nat.cast_natAbs,Int.cast_abs,Nat.cast_natAbs,Int.cast_abs,Int.cast_sum] at h
    unfold z
    rw [←Finset.sum_mul,abs_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (mul_right_comm ..)
  ext i
  by_contra heq
  have hbi := mt (hz i).mp heq
  have hbig : 1 ≤ |(b i:ℝ)| := by
    have h : 1 ≤ ((b i).natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hbi
    simpa using h
  have hy : (m:ℝ)*K ≤ |y i| := by
    unfold y
    rw [abs_mul,abs_mul,abs_of_pos (show 0<K by unfold K; positivity),
      abs_of_nonneg (Nat.cast_nonneg (orbit x (p i.rev)) : (0:ℝ) ≤ _),mul_comm (m:ℝ)]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (hf _ (bot _) (top _))).trans
      (le_mul_of_one_le_left (by positivity) hbig)) (by unfold K; positivity)
  exact transfer (by positivity) (by positivity) (one_le_pow₀ (by norm_num))
    hu (by unfold K; positivity) hsize ht hsum hpeak' ⟨i,hy⟩

theorem inside {x y z w p q L m : ℕ} (ho : Odd x) (hp : 0 < p) (hq : 0 < q)
    (hL : p+q+p ≤ L) (hm : L ≤ m) (hl : ∀ t ≤ p+q+p, m ≤ orbit x t)
    (he : orbit x p = y) (hf : orbit y q = z) (hg : orbit z p = w)
    (hs : S x p = S z p) (hd : |(y:ℝ)*z-(x:ℝ)*w| ≤ m) :
    S y q ≤ 10*L := by
  have he' : orbit x (p+q) = z := by rw [orbit_add,he,hf]
  have hz : m ≤ z := he' ▸ hl (p+q) (by omega)
  have ho' : Odd z := he' ▸ odd_orbit ho (p+q)
  have hxz : x*w ≤ y*z + m := by
    have hh : (x:ℝ)*w ≤ (y:ℝ)*z + m := by linarith only [(abs_le.mp hd).1]
    exact_mod_cast hh
  have hxy := aggregate_identity x p
  have hzw := aggregate_identity z p
  rw [he] at hxy
  rw [hg,← hs] at hzw
  have hdef : C z p * x ≤ C x p * z + 2^S x p * m := by
    linarith only [Nat.mul_le_mul_left (2^S x p) hxz,
      congrArg (· * z) hxy,congrArg (· * x) hzw]
  have hcar : C x p ≤ 2^S x p * 3^p :=
    (Nat.le_add_right ..).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (carry_scaled ho p))
  have hx : x ≤ 2*2^S x p * 3^p * z := by
    have h₁ : 1 ≤ C z p := (ShiftExternal.odd ho' hp).2.pos
    have h₂ : m ≤ 3^p*z := hz.trans (Nat.le_mul_of_pos_left _ (by positivity))
    linarith only [Nat.mul_le_mul_right x h₁,hdef,Nat.mul_le_mul_right z hcar,
      Nat.mul_le_mul_left (2^S x p) h₂]
  have hturn := (RadicalExternal.turn (show 0 < p+q by omega)
    (show p+q ≤ m by omega) (fun i hi => hl i (by omega))).2
  rw [he',S_add,he,pow_add] at hturn
  have hq' : 2^S y q ≤ 3*3^(p+q+p) := by
    apply Nat.le_of_mul_le_mul_right _ (by have := ho'.pos; positivity : 0 < 2*2^S x p*z)
    rw [pow_add 3 (p+q) p]
    linarith only [hturn,Nat.mul_le_mul_left (3*3^(p+q)) hx]
  have hpow : 2^S y q ≤ 2^(10*L) := calc
    _ ≤ 3^(p+q+p+1) := by rw [pow_succ']; exact hq'
    _ ≤ (2^2)^(p+q+p+1) := Nat.pow_le_pow_left (by decide) _
    _ ≤ 2^(10*L) := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

/-- A genuine quadruple has four distinct ordered dates. Repeated
    middle dates are counted separately by SpanExternal.logarithmic. -/
def Hit (x N L : ℕ) (u : ℝ) (p : Fin 4 → ℕ) : Prop :=
  StrictMono p ∧ p 3 ≤ N ∧ p 3-p 0 ≤ L ∧
  |(orbit x (p 1):ℝ)*orbit x (p 2)-(orbit x (p 0):ℝ)*orbit x (p 3)| ≤ u

def High (x m : ℕ) (p : Fin 4 → ℕ) : Prop :=
  ∀ t, p 0 ≤ t → t ≤ p 3 → m ≤ orbit x t

def Aligned (x L : ℕ) (p : Fin 4 → ℕ) : Prop :=
  p 0+p 3=p 1+p 2 ∧ S x (p 0)+S x (p 3)=S x (p 1)+S x (p 2) ∧
    S x (p 2)-S x (p 1) ≤ 10*L ∧ orbit x (p 3) ≤ 2^(10*L)

/-- Rigidity in four independent clock boxes. The first window alone
    needs to stay above m. The two quadruples may overlap. -/
theorem unique {r : ℕ} (hr : 0 < r) :
    ∀ᶠ k : ℕ in atTop, ∀ (x N m : ℕ) (u : ℝ) (p q : Fin 4 → ℕ), Odd x →
      1 ≤ u → (2:ℝ)^(480*k)*u ≤ m → Hit x N (r*k) u p → Hit x N (r*k) u q →
      High x m p → Aligned x (r*k) p → Aligned x (r*k) q →
      (∀ i, Nat.dist (S x (p i)) (S x (q i)) ≤ k) → p=q := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (peak hr)
  filter_upwards [eventually_ge_atTop (100+r+M)] with k hk
  intro x N m u p q ho hu hm hp hq hf hpa hqa hc
  obtain ⟨b,hb,hz,hv,hs⟩ := affine ho (by omega) hu hpa.1 hpa.2.1 hqa.1 hqa.2.1 hc
    hp.2.2.2 hq.2.2.2
  have hsiz := DriftExternal.sizes (show 100+r ≤ k by omega) hu hm
  have hmul : 1 ≤ (2:ℝ)^(14*k)*u := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hu
  have hle : ((r*k:ℕ):ℝ) ≤ (2:ℝ)^(14*k)*u := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hu)
    exact_mod_cast hsiz.2.1.trans (Nat.pow_le_pow_right (by decide) (by omega : 5*k ≤ 14*k))
  have hsize : 16*(2:ℝ)^(30*(6*k))*((r*k:ℕ)+(2:ℝ)^(14*k)*u) ≤ m := by
    calc
      _ ≤ 16*(2:ℝ)^(30*(6*k))*(2*(2^(14*k)*u)) := by gcongr; linarith
      _ = (2:ℝ)^(5+30*(6*k)+14*k)*u := by rw [pow_add,pow_add]; ring
      _ ≤ (2:ℝ)^(480*k)*u := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
          (by linarith : 0≤u)
      _ ≤ _ := hm
  exact force ho hp.1 hq.1 hpa.2.1 hp.2.2.1 hf hb hz hv hs
    ((show 0 ≤ 100*(r*k)^3 by omega).trans_lt hsiz.1) hmul hsize (hM (6*k) (by omega))

/-- Two independent outer gaps are forced to agree, in both clocks. -/
theorem regular {x N L m : ℕ} {p : Fin 4 → ℕ} {u : ℝ}
    (ho : Odd x) (hm : 100*L^3 < m) (hg : BendExternal.Gap L (((L:ℝ)^2)⁻¹))
    (hum : u ≤ m) (hu : u ≤ (2:ℝ)^L) (hh : Hit x N L u p) (hf : High x m p) :
    Aligned x L p := by
  obtain ⟨hp,_,hlen,hd⟩ := hh
  have h₁ := hp (show (0:Fin 4)<1 by decide)
  have h₂ := hp (show (1:Fin 4)<2 by decide)
  have h₃ := hp (show (2:Fin 4)<3 by decide)
  let a := p 1-p 0
  let b := p 2-p 1
  let c := p 3-p 2
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := by unfold b; omega
  have hc : 0 < c := by unfold c; omega
  have hi : p 0+a=p 1 := by unfold a; omega
  have hj : p 1+b=p 2 := by unfold b; omega
  have hl : p 2+c=p 3 := by unfold c; omega
  have hx : orbit (orbit x (p 0)) a=orbit x (p 1) := by rw [←orbit_add,hi]
  have hy : orbit (orbit x (p 1)) b=orbit x (p 2) := by rw [←orbit_add,hj]
  have hz : orbit (orbit x (p 2)) c=orbit x (p 3) := by rw [←orbit_add,hl]
  obtain ⟨he,hs⟩ := DriftExternal.paired ha hc (by omega : a≤L) (by omega : c≤L) hm hg
    (hf (p 0) le_rfl (by omega)) (hf (p 1) (by omega) (by omega))
    (hf (p 2) (by omega) (by omega)) (hf (p 3) (by omega) le_rfl)
    (fun j hj => by rw [←orbit_add]; exact hf _ (by omega) (by omega))
    (fun j hj => by rw [←orbit_add]; exact hf _ (by omega) (by omega)) hx hz (hd.trans hum)
  rw [←he] at hs hz
  have hsa := S_add x (p 0) a
  have hsb := S_add x (p 1) b
  have hsc := S_add x (p 2) c
  rw [hi] at hsa
  rw [hj] at hsb
  rw [hl,←he] at hsc
  refine ⟨by omega,by omega,?_,?_⟩
  · have := Nat.le_self_pow (by decide : 3≠0) L
    have hmid := inside (odd_orbit ho (p 0)) ha hb (by omega : a+b+a≤L) (by omega)
      (m:=m) (fun j hj => by rw [←orbit_add]; exact hf _ (by omega) (by omega))
      hx hy hz hs (hd.trans hum)
    omega
  have hy' : orbit (orbit x (p 0)) (a+b) = orbit x (p 2) := by rw [orbit_add,hx,hy]
  exact SpanExternal.corner (odd_orbit ho (p 0)) ha (by omega : 0<a+b)
    (by omega) (by omega) hu hx hy' hz hs hd

theorem boxes {x N k r a : ℕ} {F : Finset (Fin 4 → ℕ)}
    (ho : Odd x) (hr : 0 < r) (ha : orbit x a ≤ 2^(10*(r*k)))
    (hs : ∀ p ∈ F, a ≤ p 0 ∧ StrictMono p ∧ p 3 ≤ N ∧ p 3-p 0 ≤ r*k ∧
      S x (p 0)+S x (p 3) = S x (p 1)+S x (p 2) ∧
      S x (p 2)-S x (p 1) ≤ 10*(r*k) ∧ orbit x (p 3) ≤ 2^(10*(r*k)))
    (hu : ∀ p ∈ F, ∀ q ∈ F, (∀ i, Nat.dist (S x (p i)) (S x (q i)) ≤ k) → p = q) :
    F.card ≤ ((2*N+10*(r*k))/(k+1)+1)*(16*r+2)^3 := by
  let B := 2*N+10*(r*k)
  let D := 16*r+2
  let code := fun t => S x t / (k+1) % D
  let key := fun p : Fin 4 → ℕ =>
    ((S x (p 0)-S x a)/(k+1),code (p 1),code (p 2),code (p 3))
  have hm := (MarginExternal.clock_strict ho).monotone
  have cap (p) (hp : p ∈ F) : S x (p 0) - S x a ≤ B := by
    obtain ⟨h₀,h₁,h₂,_⟩ := hs p hp
    have := SpanExternal.span ho h₀ ha
    have := h₁ (by decide : (0:Fin 4)<3)
    unfold B
    omega
  refine le_trans
    (b:=(range (B/(k+1)+1) ×ˢ (range D ×ˢ (range D ×ˢ range D))).card) ?_
    (by simp [B,D,pow_succ,mul_assoc])
  refine card_le_card_of_injOn key ?_ ?_
  · intro p hp
    have hc (i) : code i ∈ range D :=
      mem_range.mpr (Nat.mod_lt _ (by unfold D;omega))
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (cap p hp))),
      mem_product.mpr ⟨hc _,mem_product.mpr ⟨hc _,hc _⟩⟩⟩
  intro p hp q hq he
  dsimp only [key] at he
  obtain ⟨he₀,he'⟩ := Prod.mk.inj he
  obtain ⟨he₁,he''⟩ := Prod.mk.inj he'
  obtain ⟨he₂,he₃⟩ := Prod.mk.inj he''
  obtain ⟨hp₀,hp',_,hp₃,hps,hpd,hph⟩ := hs p hp
  obtain ⟨hq₀,hq',_,hq₃,hqs,hqd,hqh⟩ := hs q hq
  have hpm := hp' (by decide : (0:Fin 4)<3)
  have hqm := hq' (by decide : (0:Fin 4)<3)
  have h₀ := SpanExternal.first_box (hm hp₀) (hm hq₀) he₀
  have hkr := Nat.le_mul_of_pos_left k hr
  have h₃ := SpanExternal.last_box ho hr h₀ hpm.le (by omega) hqm.le (by omega)
    hph hqh he₃
  have hpm' := hm (hp'.monotone (by decide : (1:Fin 4) ≤ 2))
  have hqm' := hm (hq'.monotone (by decide : (1:Fin 4) ≤ 2))
  have hmid : Nat.dist (S x (p 1)) (S x (q 1)) ≤ 16*r*k ∧
      Nat.dist (S x (p 2)) (S x (q 2)) ≤ 16*r*k := by
    rw [mul_assoc]
    unfold Nat.dist at h₀ h₃ ⊢
    omega
  refine hu p hp q hq (fun i => ?_)
  fin_cases i
  · exact h₀
  · exact SpanExternal.box hmid.1 he₁
  · exact SpanExternal.box hmid.2 he₂
  · exact h₃

theorem cover {N L : ℕ} {D : Finset ℕ} {F : Finset (Fin 4 → ℕ)}
    (hs : ∀ p ∈ F, StrictMono p ∧ p 3 ≤ N ∧ p 3-p 0 ≤ L ∧
      ∃ j ∈ D, p 0 ≤ j ∧ j ≤ p 3) :
    F.card ≤ D.card * (L+1)^4 := by
  classical
  have mark (p : F) : ∃ j : D, p.1 0 ≤ j.1 ∧ j.1 ≤ p.1 3 := by
    obtain ⟨j,hj,hr⟩ := (hs p.1 p.2).2.2.2
    exact ⟨⟨j,hj⟩,hr⟩
  choose J hJ using mark
  let d (p : F) (i : Fin 4) := (if i=0 then (J p).1 else p.1 i) - p.1 0
  have hd (p : F) (i : Fin 4) : d p i < L+1 := by
    have h := (hs p.1 p.2).2.2.1
    have hv := (hJ p).2
    have hi : p.1 i ≤ p.1 3 := (hs p.1 p.2).1.monotone (Fin.le_last i)
    unfold d
    split <;> omega
  let code (p : F) : D × (Fin 4 → Fin (L+1)) := (J p, fun i => ⟨d p i, hd p i⟩)
  have inj : Function.Injective code := by
    intro p q h
    have hj : (J p).1 = (J q).1 := congrArg (fun z => z.1.val) h
    have he (i : Fin 4) : d p i = d q i := congrArg (fun z => (z.2 i).val) h
    have h₀ : p.1 0 = q.1 0 := by
      have hi := he 0
      simp [d] at hi
      have hp := (hJ p).1
      have hq := (hJ q).1
      omega
    apply Subtype.ext
    funext i
    by_cases hi : i = 0
    · exact hi.symm ▸ h₀
    have hh := he i
    simp [d,hi] at hh
    have hp := (hs p.1 p.2).1.monotone (Fin.zero_le i)
    have hq := (hs q.1 q.2).1.monotone (Fin.zero_le i)
    omega
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj

/-- The triple estimate has enough unused room in its low-set budget
    to pay for a fourth index. -/
theorem allowance {k r N : ℕ} {u : ℝ} (hk : 100+r ≤ k) (hr : 0<r) (hu : 1≤u)
    (hn : (2:ℝ)^(14410*k)*u ≤ N) :
    ∃ m : ℕ, (2:ℝ)^(480*k)*u ≤ m ∧
      (m+1)*(r*k+1)^4 + ((2*N+10*(r*k))/(k+1)+1)*(16*r+2)^3 ≤
        (N/(k+1)+1)*(64*r+10)*(16*r+2)^2 := by
  obtain ⟨T,hT,ht⟩ := SpanExternal.budget hk hr hu hn
  let A := (2:ℝ)^(480*k)*u
  let m := ⌈A⌉₊
  have hm : A ≤ m := Nat.le_ceil _
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hu
  have htwo : (↑(m+1:ℕ):ℝ) ≤ 2^2*A := by
    have : (m:ℝ) < A+1 := Nat.ceil_lt_add_one (by linarith)
    push_cast
    linarith
  have hs := (DriftExternal.sizes hk hu hm).2.1
  have hs' : r*k+1 ≤ 2^(6*k) := by
    have h : 2^(5*k) < 2^(6*k) := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega)
    omega
  have hsmall : (m+1)*(r*k+1)^4 ≤ T := by
    have h : (↑(m+1:ℕ):ℝ)*(↑(r*k+1:ℕ):ℝ)^4 ≤ T := calc
      _ ≤ 2^2*A*((2:ℝ)^(6*k))^4 :=
        mul_le_mul htwo (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs') _)
          (by positivity) (by positivity)
      _ = (2:ℝ)^(2+480*k+6*k*4)*u := by unfold A; rw [pow_add,pow_add,pow_mul (2:ℝ) (6*k) 4]; ring
      _ ≤ (2:ℝ)^(14400*k)*u :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)
      _ ≤ T := hT
    exact_mod_cast h
  have hp : 0 < r*k := Nat.mul_pos hr (by omega)
  have hT' : T ≤ T*(2*(r*k)+1)*((r*k)*(r*k)) :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨m,hm,?_⟩
  have hh := Nat.mul_le_mul_right ((16*r+2)^2) ht
  refine le_trans ?_ hh
  let B := (2*N+10*(r*k))/(k+1)+1
  let D := 16*r+2
  have he : B*D^3 = B*D*D^2 := by ring
  change _ + B*D^3 ≤ (_ + B*D)*D^2
  rw [he,add_mul _ (B*D)]
  refine Nat.add_le_add ?_ le_rfl
  exact (hsmall.trans hT').trans ((Nat.le_add_right _ ((2*(r*k)+1)*(r*k))).trans
    (Nat.le_mul_of_pos_right _ (by unfold D; positivity)))

/-- All positive gap patterns together. Low windows and the segment
    before the first bounded endpoint are covered by the same argument. -/
theorem total {r : ℕ} (hr : 0<r) :
    ∀ᶠ k : ℕ in atTop, ∀ (x N : ℕ) (u : ℝ) (F : Finset (Fin 4 → ℕ)),
      Odd x → DistinctPath x (N+1) → 1 ≤ u → (2:ℝ)^(14410*k)*u ≤ N →
      u ≤ (2:ℝ)^(r*k) → (∀ p ∈ F, Hit x N (r*k) u p) →
      F.card ≤ (N/(k+1)+1)*(64*r+10)*(16*r+2)^2 := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (BendExternal.separate 1 (by norm_num))
  filter_upwards [unique hr,eventually_ge_atTop (100+r+M)] with k huniq hk
  intro x N u F ho hd hu hn hu' hF
  obtain ⟨m,hm,hb⟩ := allowance (by omega : 100+r≤k) hr hu hn
  obtain ⟨hs,_,_,hum⟩ := DriftExternal.sizes (show 100+r≤k by omega) hu hm
  have hg := hM (r*k) ((show M≤k by omega).trans (Nat.le_mul_of_pos_left _ hr))
  rw [one_add_one_eq_two,Real.rpow_neg (by positivity),Real.rpow_two] at hg
  have form (p) (hp : p ∈ F) (h : High x m p) : Aligned x (r*k) p :=
    regular ho hs hg hum hu' (hF p hp) h
  let D := (range (N+1)).filter fun i => orbit x i < m
  have hD : D.card ≤ m := SpanExternal.few hd
  have find : ∃ a : ℕ, (∀ p ∈ F, High x m p → a ≤ p 3) ∧
      ((F.filter (High x m)).Nonempty → orbit x a ≤ 2^(10*(r*k))) := by
    by_cases h : (F.filter (High x m)).Nonempty
    · obtain ⟨v,hv,he⟩ := (F.filter (High x m)).exists_min_image (fun p => p 3) h
      obtain ⟨hv',hh⟩ := mem_filter.mp hv
      exact ⟨v 3,fun p hp h => he p (mem_filter.mpr ⟨hp,h⟩),
        fun _ => (form v hv' hh).2.2.2⟩
    exact ⟨0, fun _ _ _ => Nat.zero_le _,fun he => (h he).elim⟩
  obtain ⟨a,hmin,ha⟩ := find
  let keep := fun p => High x m p ∧ a ≤ p 0
  have hgood : (F.filter keep).card ≤
      ((2*N+10*(r*k))/(k+1)+1)*(16*r+2)^3 := by
    rcases (F.filter keep).eq_empty_or_nonempty with h|⟨v,hv⟩
    · simp [h]
    obtain ⟨hv',h',_⟩ := mem_filter.mp hv
    refine boxes ho hr (ha ⟨v,mem_filter.mpr ⟨hv',h'⟩⟩) ?_ ?_
    · intro p hp
      obtain ⟨hp',hh,hl⟩ := mem_filter.mp hp
      obtain ⟨h₀,h₁,h₂,_⟩ := hF p hp'
      exact ⟨hl,h₀,h₁,h₂,(form p hp' hh).2⟩
    intro p hp q hq
    obtain ⟨hp',hh,_⟩ := mem_filter.mp hp
    obtain ⟨hq',hi,_⟩ := mem_filter.mp hq
    exact huniq x N m u p q ho hu hm (hF p hp') (hF q hq') hh (form p hp' hh) (form q hq' hi)
  have hbad : (F.filter (fun p => ¬keep p)).card ≤ (m+1)*(r*k+1)^4 := by
    have hb' := (card_insert_le a D).trans (Nat.succ_le_succ hD)
    refine le_trans (cover (N:=N) ?_) (Nat.mul_le_mul_right _ hb')
    intro p hp
    obtain ⟨hv,hv'⟩ := mem_filter.mp hp
    obtain ⟨h₀,h₁,h₂,_⟩ := hF p hv
    refine ⟨h₀,h₁,h₂,?_⟩
    by_cases ht : High x m p
    · exact ⟨a,mem_insert_self ..,(lt_of_not_ge (fun h => hv' ⟨ht,h⟩)).le,hmin p hv ht⟩
    unfold High at ht
    push Not at ht
    obtain ⟨j,hj,hj',hj''⟩ := ht
    exact ⟨j,mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),hj''⟩),hj,hj'⟩
  rw [← card_filter_add_card_filter_not (s:=F) keep, Nat.add_comm]
  exact (Nat.add_le_add hbad hgood).trans hb

/-- Uniform in all heights. F can be any finite family of qualifying
    quadruples of positions from the same N-step distinct odd path. -/
theorem logarithmic {r d : ℕ} {η : ℝ} (hd : 0<d) (hr : 2*d ≤ r)
    (hη : 0<η) (hη' : η ≤ 1) (hscale : 14410 ≤ (d:ℝ)*η) :
    ∀ᶠ N : ℕ in atTop, ∀ (x : ℕ) (F : Finset (Fin 4 → ℕ)), Odd x →
      DistinctPath x (N+1) →
      (∀ p ∈ F, Hit x N (r*(N.log2/d)) ((N:ℝ)^(1-η)) p) →
      F.card ≤ (N/(N.log2/d+1)+1)*(64*r+10)*(16*r+2)^2 := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (total (r:=r) (by omega))
  filter_upwards [SpanExternal.scales hd hr hη hη' hscale M] with N hN
  intro x F ho hp hF
  exact hM _ hN.1 x N _ F ho hp hN.2.1 hN.2.2.1 hN.2.2.2 hF

end

#print axioms weighted
#print axioms linear
#print axioms block
#print axioms peak
#print axioms offset
#print axioms affine
#print axioms uncancel
#print axioms transfer
#print axioms reflected
#print axioms force
#print axioms inside
#print axioms unique
#print axioms regular
#print axioms boxes
#print axioms cover
#print axioms allowance
#print axioms total
#print axioms logarithmic
end QuartetExternal

#check QuartetExternal.weighted
#check QuartetExternal.linear
#check QuartetExternal.block
#check QuartetExternal.peak
#check QuartetExternal.offset
#check QuartetExternal.affine
#check QuartetExternal.uncancel
#check QuartetExternal.transfer
#check QuartetExternal.reflected
#check QuartetExternal.force
#check QuartetExternal.inside
#check QuartetExternal.unique
#check QuartetExternal.regular
#check QuartetExternal.boxes
#check QuartetExternal.cover
#check QuartetExternal.allowance
#check QuartetExternal.total
#check QuartetExternal.logarithmic
