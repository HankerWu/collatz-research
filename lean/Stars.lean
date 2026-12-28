import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sum.Basic
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

/-!
# Induced matchings in a four-axis support

The three theorems compare the size of an induced matching with the
number of extra edges. The incidence map and its injectivity are explicit
hypotheses. The arithmetic construction of this map is outside this file.
-/

namespace StarExternal
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Coordinate projections are injective and their box contains
    no additional elements of the ambient support. -/
def Induced {C : Type} (S F : Finset (Fin 4 → C)) : Prop :=
  F ⊆ S ∧ (∀ a : Fin 4, Set.InjOn (fun e : Fin 4 → C => e a) (↑F : Set (Fin 4 → C))) ∧
    ∀ c ∈ S, (∀ a : Fin 4, ∃ b ∈ F, b a = c a) → c ∈ F

/-- Delete the arm at coordinate zero from every star. -/
theorem lower {P : ℕ} {C : Type} [DecidableEq (Fin 4 → C)] (v : Fin P → Fin 4 → C)
    (E : Finset (Fin 4 → C)) (axis : ∀ a, Function.Injective (fun i => v i a))
    (arm : (↥E × Fin 4) → Fin P) (inj : Function.Injective arm)
    (read : ∀ e : ↥E, ∀ a, v (arm (e,a)) a = e.val a) :
    ∃ F, Induced (univ.image v ∪ E) F ∧ F.card + E.card = P := by
  let cut (e : ↥E) := arm (e,0)
  let I := univ \ univ.image cut
  have distinct : Function.Injective v := by
    intro i j eq
    exact axis 0 (congrFun eq 0)
  have unique : Function.Injective cut := by
    intro e d eq
    exact congrArg Prod.fst (inj eq)
  refine ⟨I.image v, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  · intro a c hc b hb eq
    change c ∈ I.image v at hc
    change b ∈ I.image v at hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact congrArg v (axis a eq)
  · intro c hc box
    obtain ⟨b,hb,eq⟩ := box 0
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    rcases mem_union.mp hc with actual|extra
    · obtain ⟨j,_,rfl⟩ := mem_image.mp actual
      exact mem_image.mpr ⟨i,hi,congrArg v (axis 0 eq)⟩
    let e : ↥E := ⟨c,extra⟩
    have same : cut e = i := axis 0 ((read e 0).trans eq.symm)
    exact False.elim ((mem_sdiff.mp hi).2 (mem_image.mpr ⟨e,mem_univ _,same⟩))
  have num : (univ.image cut).card = E.card := by
    rw [card_image_of_injective _ unique,card_univ,Fintype.card_coe]
  rw [card_image_of_injective _ distinct,←num]
  unfold I
  rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]

/-- Each matching element occupies its coordinate-zero slot.
    Every extra edge has an arm whose slot remains unoccupied. -/
theorem upper {P : ℕ} {C : Type} [DecidableEq (Fin 4 → C)] (v : Fin P → Fin 4 → C)
    (E : Finset (Fin 4 → C)) (axis : ∀ a, Function.Injective (fun i => v i a))
    (arm : (↥E × Fin 4) → Fin P) (inj : Function.Injective arm)
    (read : ∀ e : ↥E, ∀ a, v (arm (e,a)) a = e.val a)
    {F : Finset (Fin 4 → C)} (h : Induced (univ.image v ∪ E) F) :
    F.card + E.card ≤ P := by
  obtain ⟨sub,project,closed⟩ := h
  have alloc (b : ↥F) : ∃ i, v i 0 = b.val 0 := by
    rcases mem_union.mp (sub b.property) with actual|extra
    · obtain ⟨i,_,eq⟩ := mem_image.mp actual
      exact ⟨i,congrFun eq 0⟩
    exact ⟨_,read ⟨b.val,extra⟩ 0⟩
  choose slot label using alloc
  have distinct : Function.Injective slot := by
    intro b d eq
    apply Subtype.ext
    apply project 0 b.property d.property
    exact (label b).symm.trans ((congrArg (fun i => v i 0) eq).trans (label d))
  have sees (e : ↥E) (a : Fin 4) (b : ↥F) (eq : slot b = arm (e,a)) :
      b.val a = e.val a := by
    have key : v (arm (e,a)) 0 = b.val 0 := eq ▸ label b
    rcases mem_union.mp (sub b.property) with actual|extra
    · obtain ⟨i,_,row⟩ := mem_image.mp actual
      have hit : i = arm (e,a) := axis 0 ((congrFun row 0).trans key.symm)
      rw [←row,hit,read]
    let d : ↥E := ⟨b.val,extra⟩
    have hit : arm (d,0) = arm (e,a) := axis 0 ((read d 0).trans key.symm)
    exact congrArg (fun u : ↥E => u.val a) (congrArg Prod.fst (inj hit))
  have missed (e : ↥E) : ∃ a, ∀ b : ↥F, slot b ≠ arm (e,a) := by
    by_contra! full
    have chosen : e.val ∈ F := by
      apply closed e.val (mem_union_right _ e.property)
      intro a
      obtain ⟨b,hb⟩ := full a
      exact ⟨b.val,b.property,sees e a b hb⟩
    have same (a : Fin 4) : slot ⟨e.val,chosen⟩ = arm (e,a) := by
      obtain ⟨b,hb⟩ := full a
      have hit : b = (⟨e.val,chosen⟩ : ↥F) :=
        Subtype.ext (project a b.property chosen (sees e a b hb))
      exact (congrArg slot hit).symm.trans hb
    exact (by decide : (0 : Fin 4) ≠ 1)
      (congrArg Prod.snd (inj ((same 0).symm.trans (same 1))))
  choose gap unused using missed
  let reserveIndex (e : ↥E) := arm (e,gap e)
  have separate : Function.Injective reserveIndex := by
    intro e d eq
    exact congrArg Prod.fst (inj eq)
  have pack : Function.Injective (Sum.elim slot reserveIndex) :=
    Sum.elim_injective.mpr ⟨distinct,separate,fun b e => unused e b⟩
  simpa only [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin] using
    Fintype.card_le_of_injective _ pack

theorem pack {P : ℕ} {C : Type} [DecidableEq (Fin 4 → C)] (v : Fin P → Fin 4 → C)
    (S E : Finset (Fin 4 → C)) (eq : S=univ.image v ∪ E) (size : S.card=P+E.card)
    (arm : (↥E × Fin 4) → Fin P) (inj : Function.Injective arm)
    (read : ∀ e : ↥E, ∀ a, v (arm (e,a)) a=e.val a) :
    4*S.card≤5*P ∧
    ((∀ a, Function.Injective (fun i => v i a)) →
      (∃ F, Induced S F ∧ F.card+S.card=2*P) ∧
      ∀ G, Induced S G → G.card+S.card≤2*P) := by
  have bound : E.card*4≤P := by
    simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
      Fintype.card_le_of_injective _ inj
  refine ⟨by omega,fun exactSize => ⟨?_,?_⟩⟩
  · obtain ⟨F,good,card⟩ := lower v E exactSize arm inj read
    exact ⟨F,(congrArg (fun T => Induced T F) eq).mpr good,by omega⟩
  intro G good
  have h := upper v E exactSize arm inj read (F:=G) ((congrArg (fun T => Induced T G) eq).mp good)
  omega

#check Induced
#check lower
#check upper
#check pack

#print axioms Induced
#print axioms lower
#print axioms upper
#print axioms pack

end
end StarExternal
