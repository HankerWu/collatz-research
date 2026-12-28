import FromForks
import FromCancel

namespace ForkHeightExternal
open Divergence Synthesis TributariesExternal ForksExternal SnapshotExternal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {x y v w i : ℕ}

/-- Pass one odd departure before a high visit; retain the odd input. -/
theorem hop (p : 0 < x) (h : 2*x < w) (e : U^[i] x = w) :
    ∃ j : ℕ, j+1 ≤ i ∧ U^[j] x % 2 = 1 ∧ U^[j] x ≤ 2*x ∧
      U^[j+1] x ≤ 2*x ∧ U^[j+1] x % 3 ≠ 0 := by
  obtain ⟨_|j,_,last,first⟩ := TollExternal.cut p 0
  · simp at last
  have bd (t : ℕ) (ht : t ≤ j+1) : U^[t] x ≤ 2*x := by
    simpa using TollExternal.short first t ht
  have le : j+1 ≤ i := by
    by_contra! lt
    have := bd i lt.le
    omega
  have odd : U^[j] x % 2 = 1 := by
    have := first j (Nat.lt_succ_self _)
    rw [oddCount_succ] at last
    split at last <;> omega
  refine ⟨j,le,odd,bd j (by omega),bd _ le_rfl,?_⟩
  rw [Function.iterate_succ_apply']
  have := two_mul_U_of_odd odd
  omega

/-- If the first common vertex is strictly beyond v on the right,
then at most one of the two immediate preimages of v can occur on the left. -/
theorem bypass (h : Port {v} x w) (ne : v ≠ w) (low : x ≠ w) (p : v%3 ≠ 0)
    (odd : y%2 = 1) (unit : y%3 ≠ 0) (edge : U y = v) :
    ∃ b, (b = y ∨ b = 2*v) ∧ b%3 ≠ 0 ∧
      x ∉ Grove {b} ∧ b ∉ Grove {x} ∧ Port {b} x w := by
  obtain ⟨hv,i,hi,pre⟩ := h
  have hv' : ∃ k : ℕ, U^[k] v = w := by
    simpa only [Grove,Set.mem_ofPred_eq,mem_singleton,exists_eq_left] using hv
  obtain ⟨k,hk⟩ := hv'
  have cycle (a : ℕ) (f : U a = v) (r : a ∈ Grove {x}) : Periodic a := by
    obtain ⟨u,hu,t,ht⟩ := r
    rw [mem_singleton] at hu
    subst u
    have le : i ≤ t := by
      by_contra! lt
      have q : U^[t+1] x = v := by rw [Function.iterate_succ_apply',ht,f]
      rcases (Nat.succ_le_of_lt lt).eq_or_lt with he|he
      · subst i; exact ne (q.symm.trans hi)
      exact pre _ he ⟨v,mem_singleton_self _,0,q.symm⟩
    refine ⟨t-i+k+1,by omega,?_⟩
    rw [Function.iterate_succ_apply,f,Function.iterate_add_apply,hk,← hi,
        ← Function.iterate_add_apply,Nat.sub_add_cancel le,ht]
  have down : U (2*v) = v := by rw [U_of_even (by omega)]; omega
  obtain ⟨b,pick,ub,fb,off⟩ :
      ∃ b, (b = y ∨ b = 2*v) ∧ b%3 ≠ 0 ∧ U b = v ∧ b ∉ Grove {x} := by
    by_cases q : y ∈ Grove {x}
    · refine ⟨2*v,Or.inr rfl,by omega,down,?_⟩
      intro r
      have := CancelExternal.periodic_inj (cycle y edge q) (cycle (2*v) down r)
        (edge.trans down.symm)
      omega
    exact ⟨y,Or.inl rfl,unit,edge,q⟩
  have skip (a : ℕ) (away : a ∉ Grove {v}) (reach : a ∈ Grove {x}) :
      a ∉ Grove {b} := by
    rintro ⟨u,hu,j,e⟩
    rw [mem_singleton] at hu
    subst u
    cases j with
    | zero =>
      change b = a at e
      exact off (e.symm ▸ reach)
    | succ j =>
      rw [Function.iterate_succ_apply,fb] at e
      exact away ⟨v,mem_singleton_self _,j,e⟩
  have first : x ∉ Grove {v} := pre 0 (Nat.pos_of_ne_zero (by
    rintro rfl
    exact low hi))
  refine ⟨b,pick,ub,skip x first ⟨x,mem_singleton_self _,0,rfl⟩,off,?_⟩
  obtain ⟨_,l⟩ := witness.mp (show Port {v} x w from ⟨hv,i,hi,pre⟩)
  obtain ⟨a,ra,r,na⟩ := l.resolve_left low
  exact witness.mpr ⟨⟨b,mem_singleton_self _,k+1,by
    rw [Function.iterate_succ_apply,fb,hk]⟩,Or.inr ⟨a,ra,r,skip a na ra⟩⟩

/-- Preserve the actual first vertex and bound the two replacement heights. -/
theorem replace_pair (px : 0 < x) (py : 0 < y) (high : 4 * max x y < w)
    (m : Port {y} x w) :
    ∃ a b, a ≤ 2*x ∧ b ≤ 8*y ∧ a%3 ≠ 0 ∧ b%3 ≠ 0 ∧
      a ∉ Grove {b} ∧ b ∉ Grove {a} ∧ Port {b} a w := by
  obtain ⟨⟨u,hu,j,hj⟩,i,hi,pre⟩ := m
  rw [mem_singleton] at hu
  subst u
  obtain ⟨r,hr,_,_,ar,ur⟩ := hop px (by omega : 2*x < w) hi
  obtain ⟨s,hs,_,_,bs,us⟩ := hop py (by omega : 2*y < w) hj
  let d := U^[s+1] y
  have sd : U^[j-(s+1)] d = w := by
    unfold d
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hs,hj]
  have pd : 0 < d := by unfold d; omega
  have bd : d ≤ 2*y := bs
  obtain ⟨t,ht,odd,zb,vb,unit⟩ := hop pd (by omega : 2*d < w) sd
  have tail : Port {U^[t+1] d} (U^[r+1] x) w := by
    unfold d
    rw [← Function.iterate_add_apply]
    exact ForksExternal.trim hi pre hr hj (by omega)
  have zu : U^[t] d % 3 ≠ 0 := fun h => us (SnapshotExternal.triple_back h).2
  have ev : U (U^[t] d) = U^[t+1] d := (Function.iterate_succ_apply' U t d).symm
  obtain ⟨b,hb,ub,q⟩ := bypass tail (by omega) (by omega) unit odd zu ev
  exact ⟨_,b,ar,by omega,ur,ub,q⟩

/-- A high first meeting has macroscopic probability, even for comparable
anchors, multiples of three or a first meeting on a cycle. -/
theorem high_mass :
    ∃ c : ℝ, 0 < c ∧ ∀ x y w : ℕ, 0 < x → 0 < y → 4 * max x y < w →
      Port {y} x w → ∃ T : ℕ, ∀ N ≥ T, ∀ M ≥ T,
        c * N * M ≤ (x:ℝ) * y *
          ↑(((range N ×ˢ range M).filter (fun p => Port {p.2} p.1 w)).card) := by
  obtain ⟨c,hc,g⟩ := ForksExternal.heavy
  refine ⟨c/16,by positivity,?_⟩
  intro x y w px py high m
  obtain ⟨a,b,ax,by',ua,ub,h,k,q⟩ := replace_pair px py high m
  obtain ⟨T,law⟩ := g a b w ua ub h k q
  have e : (a:ℝ) * b ≤ 16 * ((x:ℝ)*y) := by
    have l : (a:ℝ) ≤ 2*x := by exact_mod_cast ax
    have r : (b:ℝ) ≤ 8*y := by exact_mod_cast by'
    exact (mul_le_mul l r (by positivity) (by positivity)).trans (le_of_eq (by ring))
  refine ⟨T,?_⟩
  intro N hn M hm
  have s := (law N hn M hm).trans (mul_le_mul_of_nonneg_right e (by positivity))
  linarith only [s]

end

#check hop
#check bypass
#check replace_pair
#check high_mass

#print axioms hop
#print axioms bypass
#print axioms replace_pair
#print axioms high_mass

end ForkHeightExternal
