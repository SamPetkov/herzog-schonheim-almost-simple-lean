import CosetFiberHS
import QuotientHS
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum.Prime

/-!
# Finite certificates and the alternating group on six letters

The A₆ case uses a proof of simplicity, normalizer bounds, a list of possible
indices and the rational inequality 77/80 < 1. The remaining certificates
verify numerical inequalities for specified inputs, including the prime
powers q in [7, 105] with q ≠ 9.
-/

open scoped BigOperators Pointwise
open CosetFiberHS QuotientHS

namespace ExactCertificates

-- ==============================================================================
-- SECTION 1: PROOF FOR SOCLE A₆
-- ==============================================================================

/-- `|A₆| = 360`. -/
theorem alternatingGroup_fin6_card : Nat.card (alternatingGroup (Fin 6)) = 360 := by
  have hS6 : Nat.card (Equiv.Perm (Fin 6)) = 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have h := Subgroup.card_mul_index (alternatingGroup (Fin 6))
  rw [alternatingGroup.index_eq_two, hS6] at h
  omega

/-- Extend a permutation of `Fin 5` to `Fin 6` by fixing `5`. -/
private def extendFin5 (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 6) where
  toFun i := if h : i.val < 5 then (σ ⟨i.val, h⟩).castSucc else 5
  invFun i := if h : i.val < 5 then (σ.symm ⟨i.val, h⟩).castSucc else 5
  left_inv i := by
    by_cases h : i.val < 5
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
      ext; rfl
    · have hi : i = 5 := by ext; omega
      subst hi; simp
  right_inv i := by
    by_cases h : i.val < 5
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
      ext; rfl
    · have hi : i = 5 := by ext; omega
      subst hi; simp

private theorem extendFin5_apply_lt (σ : Equiv.Perm (Fin 5)) (i : Fin 6) (h : i.val < 5) :
    extendFin5 σ i = (σ ⟨i.val, h⟩).castSucc := dif_pos h

private theorem extendFin5_apply_five (σ : Equiv.Perm (Fin 5)) :
    extendFin5 σ 5 = 5 := rfl

private theorem extendFin5_mul (σ τ : Equiv.Perm (Fin 5)) :
    extendFin5 (σ * τ) = extendFin5 σ * extendFin5 τ := by
  refine Equiv.ext fun i => ?_
  by_cases h : i.val < 5
  · simp [extendFin5_apply_lt, h]
  · have hi : i = 5 := by ext; omega
    subst hi; simp [extendFin5_apply_five]

private theorem extendFin5_one : extendFin5 1 = 1 := by
  refine Equiv.ext fun i => ?_
  by_cases h : i.val < 5
  · rw [extendFin5_apply_lt _ _ h]; ext; rfl
  · have hi : i = 5 := by ext; omega
    subst hi; rfl

private theorem extendFin5_swap (a b : Fin 5) :
    extendFin5 (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
  refine Equiv.ext fun i => ?_
  by_cases h : i.val < 5
  · rw [extendFin5_apply_lt _ _ h]
    by_cases ha : (⟨i.val, h⟩ : Fin 5) = a
    · have hia : i = a.castSucc := Fin.ext (by simpa using congrArg Fin.val ha)
      rw [ha, Equiv.swap_apply_left, hia, Equiv.swap_apply_left]
    · by_cases hb : (⟨i.val, h⟩ : Fin 5) = b
      · have hib : i = b.castSucc := Fin.ext (by simpa using congrArg Fin.val hb)
        rw [hb, Equiv.swap_apply_right, hib, Equiv.swap_apply_right]
      · have hia : i ≠ a.castSucc := fun heq => ha (Fin.ext (by simpa using congrArg Fin.val heq))
        have hib : i ≠ b.castSucc := fun heq => hb (Fin.ext (by simpa using congrArg Fin.val heq))
        rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hia hib]
        ext; rfl
  · have hi : i = 5 := by ext; omega
    subst hi
    rw [extendFin5_apply_five]
    have ha5 : (5 : Fin 6) ≠ a.castSucc := by intro heq; have := congrArg Fin.val heq; simp at this; omega
    have hb5 : (5 : Fin 6) ≠ b.castSucc := by intro heq; have := congrArg Fin.val heq; simp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne ha5 hb5]

private theorem extendFin5_sign (σ : Equiv.Perm (Fin 5)) :
    Equiv.Perm.sign (extendFin5 σ) = Equiv.Perm.sign σ := by
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · rw [extendFin5_one, map_one, map_one]
  · intro τ a b hab ih
    rw [extendFin5_mul, extendFin5_swap, map_mul, map_mul, ih, Equiv.Perm.sign_swap hab,
        Equiv.Perm.sign_swap (Fin.castSucc_injective 5 |>.ne hab)]

private def embA5toA6 : alternatingGroup (Fin 5) →* alternatingGroup (Fin 6) where
  toFun σ := ⟨extendFin5 σ.1, by
    rw [Equiv.Perm.mem_alternatingGroup, extendFin5_sign]
    exact Equiv.Perm.mem_alternatingGroup.mp σ.2⟩
  map_one' := Subtype.ext extendFin5_one
  map_mul' σ τ := Subtype.ext (extendFin5_mul σ.1 τ.1)

private theorem embA5toA6_injective : Function.Injective embA5toA6 := by
  intro σ τ h
  apply Subtype.ext
  refine Equiv.ext fun i => ?_
  have h1 : extendFin5 σ.1 i.castSucc = extendFin5 τ.1 i.castSucc :=
    congrArg (fun g : alternatingGroup (Fin 6) => g.1 i.castSucc) h
  rw [extendFin5_apply_lt _ _ i.isLt, extendFin5_apply_lt _ _ i.isLt] at h1
  simpa using Fin.castSucc_injective 5 h1

/-- Any `g ∈ A₆` fixing `5` lies in the image of `embA5toA6`. -/
private theorem mem_range_embA5toA6_of_fix5 (g : alternatingGroup (Fin 6)) (hg5 : g.1 5 = 5) :
    ∃ σ : alternatingGroup (Fin 5), embA5toA6 σ = g := by
  have hlt : ∀ i : Fin 5, (g.1 i.castSucc).val < 5 := by
    intro i
    have hne : g.1 i.castSucc ≠ 5 := by
      intro heq
      have := g.1.injective (heq.trans hg5.symm)
      have := congrArg Fin.val this
      simp at this; omega
    have := (g.1 i.castSucc).isLt
    omega
  have hlt_inv : ∀ i : Fin 5, (g.1.symm i.castSucc).val < 5 := by
    intro i
    have hne : g.1.symm i.castSucc ≠ 5 := by
      intro heq
      have h1 : i.castSucc = g.1 5 := by rw [← heq, Equiv.apply_symm_apply]
      rw [hg5] at h1
      have := congrArg Fin.val h1; simp at this; omega
    have := (g.1.symm i.castSucc).isLt
    omega
  let σ : Equiv.Perm (Fin 5) :=
    { toFun := fun i => ⟨(g.1 i.castSucc).val, hlt i⟩
      invFun := fun i => ⟨(g.1.symm i.castSucc).val, hlt_inv i⟩
      left_inv := fun i => by
        ext
        have hcast : (⟨(g.1 i.castSucc).val, hlt i⟩ : Fin 5).castSucc = g.1 i.castSucc := by ext; rfl
        simp [hcast]
      right_inv := fun i => by
        ext
        have hcast : (⟨(g.1.symm i.castSucc).val, hlt_inv i⟩ : Fin 5).castSucc = g.1.symm i.castSucc := by
          ext; rfl
        simp [hcast] }
  have hext : extendFin5 σ = g.1 := by
    ext i
    by_cases h : i.val < 5
    · simp only [extendFin5, h, ↓reduceDIte, σ, Equiv.coe_fn_mk, Fin.val_castSucc]
      have hi : (⟨i.val, h⟩ : Fin 5).castSucc = i := by ext; rfl
      rw [hi]
    · have hi : i = 5 := by ext; omega
      subst hi; simp [extendFin5, hg5]
  have hσ_mem : σ ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, ← extendFin5_sign, hext]
    exact Equiv.Perm.mem_alternatingGroup.mp g.2
  exact ⟨⟨σ, hσ_mem⟩, Subtype.ext hext⟩

/-- For every `i : Fin 6`, there is an even permutation `π ∈ A₆` sending `i` to `5`. -/
private theorem exists_even_move_to_five (i : Fin 6) :
    ∃ π : alternatingGroup (Fin 6), π.1 i = 5 := by
  fin_cases i
  · refine ⟨⟨Equiv.swap (0 : Fin 6) 5 * Equiv.swap 1 2,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 5, by decide, rfl⟩ ⟨1, 2, by decide, rfl⟩⟩,
      by decide⟩
  · refine ⟨⟨Equiv.swap (1 : Fin 6) 5 * Equiv.swap 0 2,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 5, by decide, rfl⟩ ⟨0, 2, by decide, rfl⟩⟩,
      by decide⟩
  · refine ⟨⟨Equiv.swap (2 : Fin 6) 5 * Equiv.swap 0 1,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨2, 5, by decide, rfl⟩ ⟨0, 1, by decide, rfl⟩⟩,
      by decide⟩
  · refine ⟨⟨Equiv.swap (3 : Fin 6) 5 * Equiv.swap 0 1,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨3, 5, by decide, rfl⟩ ⟨0, 1, by decide, rfl⟩⟩,
      by decide⟩
  · refine ⟨⟨Equiv.swap (4 : Fin 6) 5 * Equiv.swap 0 1,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨4, 5, by decide, rfl⟩ ⟨0, 1, by decide, rfl⟩⟩,
      by decide⟩
  · exact ⟨1, rfl⟩

/-- Self-contained proof that `A₆` is a simple group. -/
theorem alternatingGroup_fin6_isSimpleGroup : IsSimpleGroup (alternatingGroup (Fin 6)) := by
  refine ⟨fun H hH => ?_⟩
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  · right
    -- Step 1: Reduce to showing H contains a non-identity element with a fixed point
    have hfix : ∃ h ∈ H, h ≠ 1 ∧ ∃ i : Fin 6, h.1 i = i := by
      by_contra hnofix
      push_neg at hnofix
      have hne_ex : ∃ g ∈ H, g ≠ 1 := by
        by_contra hall; push_neg at hall
        exact hbot (eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (hall g hg))
      obtain ⟨g, hgH, hg1⟩ := hne_ex
      let a : Fin 6 := 0
      let b : Fin 6 := g.1 a
      let c : Fin 6 := g.1 b
      have hba : b ≠ a := hnofix g hgH hg1 a
      have hcb : c ≠ b := hnofix g hgH hg1 b
      by_cases hca : c = a
      · -- g² fixes a, hence g² = 1, so g is a product of 3 disjoint swaps (odd sign!)
        have hg2_fix : (g * g).1 a = a := by
          change g.1 (g.1 a) = a; exact hca
        have hg2_one : g * g = 1 := by
          by_contra hne
          exact hnofix (g * g) (H.mul_mem hgH hgH) hne a hg2_fix
        have hinv : ∀ x : Fin 6, g.1 (g.1 x) = x := fun x =>
          congrArg (fun p : alternatingGroup (Fin 6) => p.1 x) hg2_one
        have h1_lt : ({a, b} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
          rw [Finset.card_pair hba.symm, Finset.card_univ, Fintype.card_fin]; decide
        obtain ⟨a₂, _, ha₂_not⟩ := Finset.exists_mem_notMem_of_card_lt_card h1_lt
        let b₂ : Fin 6 := g.1 a₂
        have ha₂_ne_a : a₂ ≠ a := fun h => ha₂_not (by simp [h])
        have ha₂_ne_b : a₂ ≠ b := fun h => ha₂_not (by simp [h])
        have hb₂_ne_a₂ : b₂ ≠ a₂ := hnofix g hgH hg1 a₂
        have hb₂_ne_a : b₂ ≠ a := fun h => ha₂_ne_b (g.1.injective (h.trans hca.symm))
        have hb₂_ne_b : b₂ ≠ b := fun h => ha₂_ne_a (g.1.injective h)
        have h2_lt : ({a, b, a₂, b₂} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
          have hle : ({a, b, a₂, b₂} : Finset (Fin 6)).card ≤ 4 := by
            calc ({a, b, a₂, b₂} : Finset (Fin 6)).card
                ≤ ({b, a₂, b₂} : Finset (Fin 6)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({a₂, b₂} : Finset (Fin 6)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ ≤ 2 + 1 + 1 := by
                  have := Finset.card_pair hb₂_ne_a₂.symm; omega
              _ = 4 := rfl
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨a₃, _, ha₃_not⟩ := Finset.exists_mem_notMem_of_card_lt_card h2_lt
        let b₃ : Fin 6 := g.1 a₃
        have ha₃_ne_a : a₃ ≠ a := fun h => ha₃_not (by simp [h])
        have ha₃_ne_b : a₃ ≠ b := fun h => ha₃_not (by simp [h])
        have ha₃_ne_a₂ : a₃ ≠ a₂ := fun h => ha₃_not (by simp [h])
        have ha₃_ne_b₂ : a₃ ≠ b₂ := fun h => ha₃_not (by simp [h])
        have hb₃_ne_a₃ : b₃ ≠ a₃ := hnofix g hgH hg1 a₃
        have hb₃_ne_a : b₃ ≠ a := fun h => ha₃_ne_b (g.1.injective (h.trans hca.symm))
        have hb₃_ne_b : b₃ ≠ b := fun h => ha₃_ne_a (g.1.injective h)
        have hb₃_ne_a₂ : b₃ ≠ a₂ := fun h => ha₃_ne_b₂ (g.1.injective (h.trans (hinv a₂).symm))
        have hb₃_ne_b₂ : b₃ ≠ b₂ := fun h => ha₃_ne_a₂ (g.1.injective h)
        have hsix : ({a, b, a₂, b₂, a₃, b₃} : Finset (Fin 6)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Fintype.card_fin, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_pair hb₃_ne_a₃.symm] <;> simp [hba.symm, ha₂_ne_a.symm, hb₂_ne_a.symm,
              ha₃_ne_a.symm, hb₃_ne_a.symm, ha₂_ne_b.symm, hb₂_ne_b.symm, ha₃_ne_b.symm,
              hb₃_ne_b.symm, hb₂_ne_a₂.symm, ha₃_ne_a₂.symm, hb₃_ne_a₂.symm, ha₃_ne_b₂.symm,
              hb₃_ne_b₂.symm]
        have hg_eq : g.1 = Equiv.swap a b * Equiv.swap a₂ b₂ * Equiv.swap a₃ b₃ := by
          refine Equiv.ext fun x => ?_
          have hx : x ∈ ({a, b, a₂, b₂, a₃, b₃} : Finset (Fin 6)) := by rw [hsix]; exact Finset.mem_univ x
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · simp [b, Equiv.swap_apply_of_ne_of_ne, ha₃_ne_a.symm, hb₃_ne_a.symm, ha₂_ne_a.symm, hb₂_ne_a.symm]
          · simp [Equiv.swap_apply_of_ne_of_ne, ha₃_ne_b.symm, hb₃_ne_b.symm, ha₂_ne_b.symm, hb₂_ne_b.symm]
            exact hca
          · simp [b₂, Equiv.swap_apply_of_ne_of_ne, ha₃_ne_a₂.symm, hb₃_ne_a₂.symm, hb₂_ne_a, hb₂_ne_b]
          · simp [Equiv.swap_apply_of_ne_of_ne, ha₃_ne_b₂.symm, hb₃_ne_b₂.symm, ha₂_ne_a, ha₂_ne_b]
            exact hinv a₂
          · simp [b₃, Equiv.swap_apply_of_ne_of_ne, hb₃_ne_a₂, hb₃_ne_b₂, hb₃_ne_a, hb₃_ne_b]
          · simp [Equiv.swap_apply_of_ne_of_ne, ha₃_ne_a₂, ha₃_ne_b₂, ha₃_ne_a, ha₃_ne_b]
            exact hinv a₃
        have hsign1 : Equiv.Perm.sign g.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp g.2
        rw [hg_eq, map_mul, map_mul, Equiv.Perm.sign_swap hba.symm,
            Equiv.Perm.sign_swap hb₂_ne_a₂.symm, Equiv.Perm.sign_swap hb₃_ne_a₃.symm] at hsign1
        norm_num at hsign1
      · -- c ≠ a; split on whether g c = a (3-cycle) or g c ≠ a
        let d : Fin 6 := g.1 c
        have hdc : d ≠ c := hnofix g hgH hg1 c
        have hdb : d ≠ b := fun h => hca (g.1.injective h)
        by_cases hda : d = a
        · -- {a, b, c} is a 3-cycle of g; pick e ∉ {a, b, c}, take commutator with 3-cycle (a, b, e)
          have hlt3 : ({a, b, c} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hcb.symm, Finset.card_univ, Fintype.card_fin]
            · decide
            · simp [Ne.symm hba, Ne.symm hca]
          obtain ⟨e, _, he_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt3
          have hea : e ≠ a := fun h => he_not (by simp [h])
          have heb : e ≠ b := fun h => he_not (by simp [h])
          have hec : e ≠ c := fun h => he_not (by simp [h])
          let f : Fin 6 := g.1 e
          let k : Fin 6 := g.1 f
          have hfe : f ≠ e := hnofix g hgH hg1 e
          have hfa : f ≠ a := fun h => hec (g.1.injective (h.trans hda.symm))
          have hfb : f ≠ b := fun h => hea (g.1.injective h)
          have hfc : f ≠ c := fun h => heb (g.1.injective h)
          have hkf : k ≠ f := hnofix g hgH hg1 f
          have hka : k ≠ a := fun h => hfc (g.1.injective (h.trans hda.symm))
          have hkb : k ≠ b := fun h => hfa (g.1.injective h)
          have hkc : k ≠ c := fun h => hfb (g.1.injective h)
          have hke : k ≠ e := by
            intro hke_eq
            -- Wait: if g f = e then g² fixes e, impossible since 6 - 5 = 1 point left would be fixed!
            have hlt5 : ({a, b, c, e, f} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
              have hle : ({a, b, c, e, f} : Finset (Fin 6)).card ≤ 5 := by
                calc ({a, b, c, e, f} : Finset (Fin 6)).card
                    ≤ ({b, c, e, f} : Finset (Fin 6)).card + 1 := Finset.card_insert_le _ _
                  _ ≤ ({c, e, f} : Finset (Fin 6)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                  _ ≤ ({e, f} : Finset (Fin 6)).card + 1 + 1 + 1 :=
                      Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
                  _ ≤ 2 + 1 + 1 + 1 := by have := Finset.card_pair hfe.symm; omega
                  _ = 5 := rfl
              rw [Finset.card_univ, Fintype.card_fin]; omega
            obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt5
            have hza : z ≠ a := fun h => hz_not (by simp [h])
            have hzb : z ≠ b := fun h => hz_not (by simp [h])
            have hzc : z ≠ c := fun h => hz_not (by simp [h])
            have hze : z ≠ e := fun h => hz_not (by simp [h])
            have hzf : z ≠ f := fun h => hz_not (by simp [h])
            have hgz_not : g.1 z ∉ ({a, b, c, e, f} : Finset (Fin 6)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hzc (g.1.injective (h.trans hda.symm)),
                     fun h => hza (g.1.injective h),
                     fun h => hzb (g.1.injective h),
                     fun h => hzf (g.1.injective (h.trans hke_eq.symm)),
                     fun h => hze (g.1.injective h)⟩
            have hcard5 : ({a, b, c, e, f} : Finset (Fin 6)).card = 5 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem, Finset.card_pair hfe.symm]
              · simp [Ne.symm hec, Ne.symm hfc]
              · simp [Ne.symm hcb, Ne.symm heb, Ne.symm hfb]
              · simp [Ne.symm hba, Ne.symm hca, Ne.symm hea, Ne.symm hfa]
            have hcomp : (Finset.univ \ ({a, b, c, e, f} : Finset (Fin 6))).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                  Finset.card_univ, Fintype.card_fin, hcard5]
            rcases Finset.card_eq_one.mp hcomp with ⟨w, hw⟩
            have hz_w : z = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_not⟩)
            have hgz_w : g.1 z = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hgz_not⟩)
            exact hnofix g hgH hg1 z (hgz_w.trans hz_w.symm)
          -- Now {e, f, k} is disjoint from {a, b, c} and g k = e!
          have hgk : g.1 k = e := by
            have hcard5 : ({a, b, c, f, k} : Finset (Fin 6)).card = 5 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem, Finset.card_pair hkf.symm]
              · simp [Ne.symm hfc, Ne.symm hkc]
              · simp [Ne.symm hcb, Ne.symm hfb, Ne.symm hkb]
              · simp [Ne.symm hba, Ne.symm hca, Ne.symm hfa, Ne.symm hka]
            have hgk_not : g.1 k ∉ ({a, b, c, f, k} : Finset (Fin 6)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hkc (g.1.injective (h.trans hda.symm)),
                     fun h => hka (g.1.injective h),
                     fun h => hkb (g.1.injective h),
                     fun h => hke (g.1.injective h),
                     hnofix g hgH hg1 k⟩
            have he_not5 : e ∉ ({a, b, c, f, k} : Finset (Fin 6)) := by
              simp [hea, heb, hec, hfe.symm, hke.symm]
            have hcomp : (Finset.univ \ ({a, b, c, f, k} : Finset (Fin 6))).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                  Finset.card_univ, Fintype.card_fin, hcard5]
            rcases Finset.card_eq_one.mp hcomp with ⟨w, hw⟩
            have h1 : g.1 k = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hgk_not⟩)
            have h2 : e = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he_not5⟩)
            exact h1.trans h2.symm
          -- Commutator h = t * g * t⁻¹ * g⁻¹ with t = swap a e * swap a b ∈ A₆
          let t : alternatingGroup (Fin 6) :=
            ⟨Equiv.swap a e * Equiv.swap a b,
             Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, e, hea.symm, rfl⟩ ⟨a, b, hba.symm, rfl⟩⟩
          let h : alternatingGroup (Fin 6) := t * g * t⁻¹ * g⁻¹
          have hhH : h ∈ H := H.mul_mem (hH.conj_mem g hgH t) (H.inv_mem hgH)
          have htf : t.1 f = f := by
            change Equiv.swap a e (Equiv.swap a b f) = f
            rw [Equiv.swap_apply_of_ne_of_ne hfa hfb, Equiv.swap_apply_of_ne_of_ne hfa hfe]
          have htk : t.1 k = k := by
            change Equiv.swap a e (Equiv.swap a b k) = k
            rw [Equiv.swap_apply_of_ne_of_ne hka hkb, Equiv.swap_apply_of_ne_of_ne hka hke]
          have hte : t.1 e = a := by
            change Equiv.swap a e (Equiv.swap a b e) = a
            rw [Equiv.swap_apply_of_ne_of_ne hea heb, Equiv.swap_apply_right]
          have hfix_k : h.1 k = k := by
            have hgi : g.1.symm k = f := g.1.symm_apply_eq.mpr rfl
            have hti : t.1.symm f = f := t.1.symm_apply_eq.mpr htf.symm
            change t.1 (g.1 (t.1.symm (g.1.symm k))) = k
            rw [hgi, hti]; exact htk
          have hh_ne1 : h ≠ 1 := by
            intro h1
            have hhe : h.1 e = e := congrArg (fun p : alternatingGroup (Fin 6) => p.1 e) h1
            have hgi : g.1.symm e = k := g.1.symm_apply_eq.mpr hgk.symm
            have hti : t.1.symm k = k := t.1.symm_apply_eq.mpr htk.symm
            have hhe' : h.1 e = a := by
              change t.1 (g.1 (t.1.symm (g.1.symm e))) = a
              rw [hgi, hti, hgk, hte]
            exact hea (hhe.symm.trans hhe')
          exact hnofix h hhH hh_ne1 k hfix_k
        · -- d = g c ∉ {a, b, c}; pick x ∈ Fin 6 \ {a, b, c, d} with g x ∉ {a, b, c}, use t = swap a c * swap a b
          have hcard4 : ({a, b, c, d} : Finset (Fin 6)).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_pair hdc.symm]
            · simp [Ne.symm hcb, Ne.symm hdb]
            · simp [Ne.symm hba, Ne.symm hca, Ne.symm hda]
          have hcomp2 : (Finset.univ \ ({a, b, c, d} : Finset (Fin 6))).card = 2 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                Finset.card_univ, Fintype.card_fin, hcard4]
          rcases Finset.card_eq_two.mp hcomp2 with ⟨x₁, x₂, hx12, hset2⟩
          have hx1_not : x₁ ∉ ({a, b, c, d} : Finset (Fin 6)) :=
            (Finset.mem_sdiff.mp (hset2 ▸ Finset.mem_insert_self x₁ {x₂})).2
          have hx2_not : x₂ ∉ ({a, b, c, d} : Finset (Fin 6)) :=
            (Finset.mem_sdiff.mp (hset2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂))).2
          have hex : ∃ x : Fin 6, x ∉ ({a, b, c, d} : Finset (Fin 6)) ∧ g.1 x ∉ ({a, b, c} : Finset (Fin 6)) := by
            by_cases h1 : g.1 x₁ = a
            · refine ⟨x₂, hx2_not, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h => hx12 (g.1.injective (h1.trans h.symm)),
                      fun h => hx2_not (by simp [g.1.injective h]),
                      fun h => hx2_not (by simp [g.1.injective h])⟩
            · refine ⟨x₁, hx1_not, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨h1,
                      fun h => hx1_not (by simp [g.1.injective h]),
                      fun h => hx1_not (by simp [g.1.injective h])⟩
          obtain ⟨x, hx_not, hgx_not⟩ := hex
          have hxa : x ≠ a := fun h => hx_not (by simp [h])
          have hxb : x ≠ b := fun h => hx_not (by simp [h])
          have hxc : x ≠ c := fun h => hx_not (by simp [h])
          have hgxa : g.1 x ≠ a := fun h => hgx_not (by simp [h])
          have hgxb : g.1 x ≠ b := fun h => hgx_not (by simp [h])
          have hgxc : g.1 x ≠ c := fun h => hgx_not (by simp [h])
          let t : alternatingGroup (Fin 6) :=
            ⟨Equiv.swap a c * Equiv.swap a b,
             Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, c, Ne.symm hca, rfl⟩ ⟨a, b, hba.symm, rfl⟩⟩
          let h : alternatingGroup (Fin 6) := t * g * t⁻¹ * g⁻¹
          have hhH : h ∈ H := H.mul_mem (hH.conj_mem g hgH t) (H.inv_mem hgH)
          have htx : t.1 x = x := by
            change Equiv.swap a c (Equiv.swap a b x) = x
            rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxc]
          have htgx : t.1 (g.1 x) = g.1 x := by
            change Equiv.swap a c (Equiv.swap a b (g.1 x)) = g.1 x
            rw [Equiv.swap_apply_of_ne_of_ne hgxa hgxb, Equiv.swap_apply_of_ne_of_ne hgxa hgxc]
          have htc : t.1 c = a := by
            change Equiv.swap a c (Equiv.swap a b c) = a
            rw [Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_right]
          have htb : t.1 b = c := by
            change Equiv.swap a c (Equiv.swap a b b) = c
            rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
          have hfix_gx : h.1 (g.1 x) = g.1 x := by
            have hgi : g.1.symm (g.1 x) = x := Equiv.symm_apply_apply g.1 x
            have hti : t.1.symm x = x := t.1.symm_apply_eq.mpr htx.symm
            change t.1 (g.1 (t.1.symm (g.1.symm (g.1 x)))) = g.1 x
            rw [hgi, hti, htgx]
          have hh_ne1 : h ≠ 1 := by
            intro h1
            have hhd : h.1 d = d := congrArg (fun p : alternatingGroup (Fin 6) => p.1 d) h1
            have hgi : g.1.symm d = c := g.1.symm_apply_eq.mpr rfl
            have hti : t.1.symm c = b := t.1.symm_apply_eq.mpr htb.symm
            have hhd' : h.1 d = a := by
              change t.1 (g.1 (t.1.symm (g.1.symm d))) = a
              rw [hgi, hti]; exact htc
            exact hda (hhd.symm.trans hhd')
          exact hnofix h hhH hh_ne1 (g.1 x) hfix_gx
    -- Step 2: Conjugate the fixed-point element to fix 5, pull back to simple A₅, obtain a 3-cycle!
    obtain ⟨h, hhH, hh1, i, hi⟩ := hfix
    obtain ⟨π, hπi⟩ := exists_even_move_to_five i
    let h' : alternatingGroup (Fin 6) := π * h * π⁻¹
    have hh'H : h' ∈ H := hH.conj_mem h hhH π
    have hh'1 : h' ≠ 1 := by
      intro heq
      have : h = 1 := by
        calc h = π⁻¹ * h' * π := by dsimp only [h']; group
          _ = π⁻¹ * 1 * π := by rw [heq]
          _ = 1 := by group
      exact hh1 this
    have hh'5 : h'.1 5 = 5 := by
      change π.1 (h.1 (π.1.symm 5)) = 5
      have hsymm : π.1.symm 5 = i := π.1.symm_apply_eq.mpr hπi.symm
      rw [hsymm, hi, hπi]
    obtain ⟨σ, hσ⟩ := mem_range_embA5toA6_of_fix5 h' hh'5
    let K5 : Subgroup (alternatingGroup (Fin 5)) := H.comap embA5toA6
    haveI : K5.Normal := ⟨fun x hx y => by
      change embA5toA6 (y * x * y⁻¹) ∈ H
      rw [map_mul, map_mul, map_inv]
      exact hH.conj_mem _ hx _⟩
    have hK5_ne : K5 ≠ ⊥ := by
      intro hbot5
      have hσ_mem : σ ∈ K5 := by change embA5toA6 σ ∈ H; rwa [hσ]
      rw [hbot5, Subgroup.mem_bot] at hσ_mem
      apply hh'1
      rw [← hσ, hσ_mem, map_one]
    have hK5_top : K5 = ⊤ :=
      (alternatingGroup.isSimpleGroup_five.eq_bot_or_eq_top_of_normal K5 inferInstance).resolve_left hK5_ne
    let c5 : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap (0 : Fin 5) 2 * Equiv.swap 0 1,
       Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 2, by decide, rfl⟩ ⟨0, 1, by decide, rfl⟩⟩
    have hc6_mem : embA5toA6 c5 ∈ H := by
      have : c5 ∈ K5 := by rw [hK5_top]; trivial
      exact this
    have hc6_eq : (embA5toA6 c5).1 = Equiv.swap (0 : Fin 6) 2 * Equiv.swap 0 1 := by
      change extendFin5 (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 0 1) = _
      rw [extendFin5_mul, extendFin5_swap, extendFin5_swap]
      rfl
    have hc6_three : Equiv.Perm.IsThreeCycle (embA5toA6 c5).1 := by
      rw [hc6_eq]
      exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
    have hnc : Subgroup.normalClosure ({embA5toA6 c5} : Set (alternatingGroup (Fin 6))) = ⊤ := by
      have h1 := Equiv.Perm.IsThreeCycle.alternating_normalClosure (α := Fin 6) (by decide) hc6_three
      convert h1 using 2
    rw [eq_top_iff, ← hnc]
    exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hc6_mem)

/-- Every proper subgroup of `A₆` has index `≥ 6` (by simplicity of `A₆`). -/
theorem alternatingGroup_fin6_index_ge_six
    (K : Subgroup (alternatingGroup (Fin 6))) (hK : K ≠ ⊤) : 6 ≤ K.index := by
  classical
  let φ : alternatingGroup (Fin 6) →* Equiv.Perm (alternatingGroup (Fin 6) ⧸ K) :=
    MulAction.toPermHom (alternatingGroup (Fin 6)) (alternatingGroup (Fin 6) ⧸ K)
  have hker_le : φ.ker ≤ K := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    let q1 : alternatingGroup (Fin 6) ⧸ K := QuotientGroup.mk (1 : alternatingGroup (Fin 6))
    have h1 : φ g q1 = q1 := by rw [hg]; rfl
    change (QuotientGroup.mk (g * 1) : alternatingGroup (Fin 6) ⧸ K) = QuotientGroup.mk 1 at h1
    rw [mul_one] at h1
    have hmem : 1⁻¹ * g ∈ K := QuotientGroup.eq.mp h1.symm
    simpa using hmem
  have hker_ne_top : φ.ker ≠ ⊤ := fun htop => hK (eq_top_iff.mpr (htop ▸ hker_le))
  have hker_bot : φ.ker = ⊥ :=
    (alternatingGroup_fin6_isSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right
      hker_ne_top
  have hφ_inj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  have hdvd : Nat.card (alternatingGroup (Fin 6)) ∣
      Nat.card (Equiv.Perm (alternatingGroup (Fin 6) ⧸ K)) := by
    have hcard_range : Nat.card φ.range = Nat.card (alternatingGroup (Fin 6)) :=
      Nat.card_congr (Equiv.ofInjective φ hφ_inj).symm
    rw [← hcard_range]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have hperm : Nat.card (Equiv.Perm (alternatingGroup (Fin 6) ⧸ K)) = (K.index).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  rw [alternatingGroup_fin6_card, hperm] at hdvd
  by_contra hlt
  push_neg at hlt
  have hidx_lt : K.index < 6 := hlt
  interval_cases K.index <;> simp [Nat.factorial] at hdvd

/-- For any element `x ∈ A₆` of order `5`, its normalizer in `A₆` has order `≤ 10`. -/
theorem normalizer_order5_card_le_ten
    (x : alternatingGroup (Fin 6)) (hx : orderOf x = 5) :
    Nat.card (Subgroup.zpowers x).normalizer ≤ 10 := by
  classical
  have hx1_ord : orderOf x.1 = 5 := by rw [Subgroup.orderOf_coe x]; exact hx
  have hx1_pow5 : x.1 ^ 5 = 1 := by rw [← hx1_ord]; exact pow_orderOf_eq_one x.1
  have hx1_ne1 : x.1 ≠ 1 := by intro h; rw [h, orderOf_one] at hx1_ord; omega
  have hex_a : ∃ a : Fin 6, x.1 a ≠ a := by
    by_contra hall; push_neg at hall
    exact hx1_ne1 (Equiv.ext hall)
  obtain ⟨a, ha⟩ := hex_a
  let f : Fin 5 → Fin 6 := fun k => (x.1 ^ (k : ℕ)) a
  have hf_pow : ∀ n : ℕ, (x.1 ^ n) a = f ⟨n % 5, Nat.mod_lt n (by decide)⟩ := by
    intro n
    have hdiv : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hx1_pow5, one_pow, one_mul]
  have hf_inj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    wlog hlt : j.val < k.val generalizing j k
    · exact this hjk.symm (Ne.symm hne) (by omega)
    let d : ℕ := k.val - j.val
    have hd_pos : 0 < d := by omega
    have hd_lt : d < 5 := by omega
    have hfix_d : (x.1 ^ d) a = a := by
      have hkj : j.val + d = k.val := by omega
      have h1 : (x.1 ^ j.val) ((x.1 ^ d) a) = (x.1 ^ j.val) a := by
        change ((x.1 ^ j.val) * (x.1 ^ d)) a = (x.1 ^ j.val) a
        rw [← pow_add, hkj]; exact hjk.symm
      exact (x.1 ^ j.val).injective h1
    have hfix_mul : ∀ m : ℕ, (x.1 ^ (d * m)) a = a := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, pow_add]; change (x.1 ^ (d * m)) ((x.1 ^ d) a) = a; rw [hfix_d, ih]
    have hfix1 : x.1 a = a := by
      interval_cases d
      · simpa using hfix_d
      · have h := hfix_mul 3; rw [hf_pow] at h; simpa [f] using h
      · have h := hfix_mul 2; rw [hf_pow] at h; simpa [f] using h
      · have h := hfix_mul 4; rw [hf_pow] at h; simpa [f] using h
    exact ha hfix1
  let O : Finset (Fin 6) := Finset.univ.image f
  have hO_card : O.card = 5 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcomp_card : (Finset.univ \ O).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hO_card]
  rcases Finset.card_eq_one.mp hcomp_card with ⟨i₀, hi₀_eq⟩
  have hi₀_notO : i₀ ∉ O :=
    (Finset.mem_sdiff.mp (hi₀_eq ▸ Finset.mem_singleton_self i₀)).2
  have hmem_O_or : ∀ j : Fin 6, j = i₀ ∨ ∃ m : Fin 5, j = f m := by
    intro j
    by_cases hj : j ∈ O
    · right; rcases Finset.mem_image.mp hj with ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
    · left
      exact Finset.mem_singleton.mp (hi₀_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
  have hx_f : ∀ m : Fin 5, x.1 (f m) = f ⟨(m.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by
    intro m
    change (x.1 * x.1 ^ m.val) a = _
    rw [← pow_succ', hf_pow]
  have hx_i₀ : x.1 i₀ = i₀ := by
    rcases hmem_O_or (x.1 i₀) with h | ⟨m, hm⟩
    · exact h
    · exfalso
      let m' : Fin 5 := ⟨(m.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
      have h1 : x.1 (f m') = f m := by
        rw [hx_f m']
        congr 1; ext; dsimp [m']; omega
      have h2 : i₀ = f m' := x.1.injective (hm.trans h1.symm)
      exact hi₀_notO (h2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ m'))
  have hx_pow_f : ∀ k : ℕ, ∀ m : Fin 5,
      (x.1 ^ k) (f m) = f ⟨(k + m.val) % 5, Nat.mod_lt _ (by decide)⟩ := by
    intro k m
    change ((x.1 ^ k) * (x.1 ^ m.val)) a = _
    rw [← pow_add, hf_pow]
  have hx_pow_i₀ : ∀ k : ℕ, (x.1 ^ k) i₀ = i₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ']; change x.1 ((x.1 ^ k) i₀) = i₀; rw [ih, hx_i₀]
  have huniq_fix : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ j : Fin 6, (x.1 ^ k) j = j → j = i₀ := by
    intro k hk1 hk4 j hj
    rcases hmem_O_or j with rfl | ⟨m, rfl⟩
    · rfl
    · exfalso
      rw [hx_pow_f] at hj
      have hm := congrArg Fin.val (hf_inj hj)
      dsimp only at hm
      omega
  -- Every g ∈ N_{A₆}(⟨x⟩) yields (k ∈ {1, 4}, r : Fin 5) uniquely determining g
  have hconj_data : ∀ g : (Subgroup.zpowers x).normalizer,
      ∃ b : Bool, ∃ r : Fin 5,
        g.1.1 i₀ = i₀ ∧
        ∀ m : Fin 5, g.1.1 (f m) = f ⟨((if b then 1 else 4) * m.val + r.val) % 5, Nat.mod_lt _ (by decide)⟩ := by
    intro g
    have hg_mem : g.1 * x * g.1⁻¹ ∈ Subgroup.zpowers x :=
      (Subgroup.mem_normalizer_iff.mp g.2 x).mp (Subgroup.mem_zpowers x)
    rcases Subgroup.mem_zpowers_iff.mp hg_mem with ⟨z, hz⟩
    let k : ℕ := (z % 5).toNat
    have hk_lt : k < 5 := by
      have h1 : 0 ≤ z % 5 := Int.emod_nonneg z (by decide)
      have h2 : z % 5 < 5 := Int.emod_lt_of_pos z (by decide)
      omega
    have hx_zpow : x ^ z = x ^ k := by
      have hz_eq : z = 5 * (z / 5) + z % 5 := (Int.mul_ediv_add_emod z 5).symm
      have hk_int : (k : ℤ) = z % 5 := Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))
      conv_lhs => rw [hz_eq, zpow_add, zpow_mul, zpow_ofNat, ← hx, pow_orderOf_eq_one, one_zpow, one_mul,
        ← hk_int, zpow_natCast]
    have hconj : g.1 * x * g.1⁻¹ = x ^ k := hx_zpow ▸ hz.symm
    have hk_ne0 : k ≠ 0 := by
      intro hk0; rw [hk0, pow_zero] at hconj
      have : x = 1 := by
        calc x = g.1⁻¹ * (g.1 * x * g.1⁻¹) * g.1 := by group
          _ = g.1⁻¹ * 1 * g.1 := by rw [hconj]
          _ = 1 := by group
      rw [this, orderOf_one] at hx; omega
    have hg_comm : g.1.1 * x.1 = x.1 ^ k * g.1.1 := by
      have h1 : g.1 * x = x ^ k * g.1 := by rw [← hconj]; group
      have h2 := congrArg Subtype.val h1
      simpa using h2
    have hg_pow : ∀ m : ℕ, g.1.1 * x.1 ^ m = x.1 ^ (k * m) * g.1.1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc g.1.1 * x.1 ^ (m + 1) = (g.1.1 * x.1 ^ m) * x.1 := by rw [pow_succ, mul_assoc]
          _ = (x.1 ^ (k * m) * g.1.1) * x.1 := by rw [ih]
          _ = x.1 ^ (k * m) * (g.1.1 * x.1) := by rw [mul_assoc]
          _ = x.1 ^ (k * m) * (x.1 ^ k * g.1.1) := by rw [hg_comm]
          _ = x.1 ^ (k * (m + 1)) * g.1.1 := by rw [← mul_assoc, ← pow_add, Nat.mul_succ]
    have hgi₀ : g.1.1 i₀ = i₀ := by
      apply huniq_fix k (by omega) (by omega)
      have h1 := congrArg (fun p : Equiv.Perm (Fin 6) => p i₀) hg_comm
      change g.1.1 (x.1 i₀) = (x.1 ^ k) (g.1.1 i₀) at h1
      rw [hx_i₀] at h1; exact h1.symm
    have hga_O : g.1.1 a ∈ O := by
      rcases hmem_O_or (g.1.1 a) with h | ⟨r, hr⟩
      · exfalso
        have : a = i₀ := g.1.1.injective (h.trans hgi₀.symm)
        exact ha (this ▸ hx_i₀)
      · exact hr ▸ Finset.mem_image_of_mem f (Finset.mem_univ r)
    rcases Finset.mem_image.mp hga_O with ⟨r, _, hr⟩
    have hgf : ∀ m : Fin 5, g.1.1 (f m) = f ⟨(k * m.val + r.val) % 5, Nat.mod_lt _ (by decide)⟩ := by
      intro m
      have h1 := congrArg (fun p : Equiv.Perm (Fin 6) => p a) (hg_pow m.val)
      change g.1.1 (f m) = (x.1 ^ (k * m.val)) (g.1.1 a) at h1
      rw [h1, ← hr, hx_pow_f]
    -- Rule out k = 2 and k = 3 using sign((x^r)⁻¹ * g) = 1
    let h : Equiv.Perm (Fin 6) := (x.1 ^ r.val)⁻¹ * g.1.1
    have hh_sign : Equiv.Perm.sign h = 1 := by
      simp only [h, map_mul, map_inv, map_pow,
        Equiv.Perm.mem_alternatingGroup.mp x.2, Equiv.Perm.mem_alternatingGroup.mp g.1.2,
        one_pow, inv_one, mul_one]
    have hhi₀ : h i₀ = i₀ := by
      change (x.1 ^ r.val).symm (g.1.1 i₀) = i₀
      rw [hgi₀]; exact (x.1 ^ r.val).symm_apply_eq.mpr (hx_pow_i₀ r.val).symm
    have hhf : ∀ m : Fin 5, h (f m) = f ⟨(k * m.val) % 5, Nat.mod_lt _ (by decide)⟩ := by
      intro m
      change (x.1 ^ r.val).symm (g.1.1 (f m)) = _
      rw [hgf m, (x.1 ^ r.val).symm_apply_eq, hx_pow_f]
      congr 1; ext; dsimp only; omega
    have hne : ∀ u v : Fin 5, u ≠ v → f u ≠ f v := fun u v huv => hf_inj.ne huv
    have hk_not2 : k ≠ 2 := by
      intro hk2
      have heq : h = Equiv.swap (f 1) (f 3) * Equiv.swap (f 1) (f 4) * Equiv.swap (f 1) (f 2) := by
        refine Equiv.ext fun j => ?_
        rcases hmem_O_or j with hj | ⟨m, rfl⟩
        · rw [hj]
          have hni : ∀ u : Fin 5, i₀ ≠ f u := fun u hu =>
            hi₀_notO (hu ▸ Finset.mem_image_of_mem f (Finset.mem_univ u))
          simp [hhi₀, Equiv.swap_apply_of_ne_of_ne, hni]
        · fin_cases m
          · have := hhf 0; rw [hk2] at this
            simp [this, Equiv.swap_apply_of_ne_of_ne, hne 0 1 (by decide), hne 0 2 (by decide),
                  hne 0 3 (by decide), hne 0 4 (by decide)]
          · have := hhf 1; rw [hk2] at this
            simp [this, Equiv.swap_apply_of_ne_of_ne, hne 2 1 (by decide), hne 2 3 (by decide),
                  hne 2 4 (by decide)]
          · have := hhf 2; rw [hk2] at this
            simp [this, Equiv.swap_apply_of_ne_of_ne, hne 4 1 (by decide), hne 4 3 (by decide)]
          · have := hhf 3; rw [hk2] at this
            simp [this, Equiv.swap_apply_of_ne_of_ne, hne 3 1 (by decide), hne 3 2 (by decide),
                  hne 3 4 (by decide)]
          · have := hhf 4; rw [hk2] at this
            simp [this, Equiv.swap_apply_of_ne_of_ne, hne 4 1 (by decide), hne 4 2 (by decide)]
      rw [heq, map_mul, map_mul,
          Equiv.Perm.sign_swap (hne 1 3 (by decide)),
          Equiv.Perm.sign_swap (hne 1 4 (by decide)),
          Equiv.Perm.sign_swap (hne 1 2 (by decide))] at hh_sign
      norm_num at hh_sign
    have hk_not3 : k ≠ 3 := by
      intro hk3
      have heq : h = Equiv.swap (f 1) (f 2) * Equiv.swap (f 1) (f 4) * Equiv.swap (f 1) (f 3) := by
        refine Equiv.ext fun j => ?_
        rcases hmem_O_or j with hj | ⟨m, rfl⟩
        · rw [hj]
          have hni : ∀ u : Fin 5, i₀ ≠ f u := fun u hu =>
            hi₀_notO (hu ▸ Finset.mem_image_of_mem f (Finset.mem_univ u))
          simp [hhi₀, Equiv.swap_apply_of_ne_of_ne, hni]
        · fin_cases m
          · have := hhf 0; rw [hk3] at this
            simp [this, Equiv.swap_apply_of_ne_of_ne, hne 0 1 (by decide), hne 0 2 (by decide),
                  hne 0 3 (by decide), hne 0 4 (by decide)]
          · have := hhf 1; rw [hk3] at this
            simp [this, Equiv.swap_apply_of_ne_of_ne, hne 3 1 (by decide), hne 3 2 (by decide),
                  hne 3 4 (by decide)]
          · have := hhf 2; rw [hk3] at this
            simp [this, Equiv.swap_apply_of_ne_of_ne, hne 2 1 (by decide), hne 2 3 (by decide),
                  hne 2 4 (by decide)]
          · have := hhf 3; rw [hk3] at this
            simp [this, Equiv.swap_apply_of_ne_of_ne, hne 4 1 (by decide), hne 4 2 (by decide)]
          · have := hhf 4; rw [hk3] at this
            simp [this, Equiv.swap_apply_of_ne_of_ne, hne 4 1 (by decide), hne 4 3 (by decide)]
      rw [heq, map_mul, map_mul,
          Equiv.Perm.sign_swap (hne 1 2 (by decide)),
          Equiv.Perm.sign_swap (hne 1 4 (by decide)),
          Equiv.Perm.sign_swap (hne 1 3 (by decide))] at hh_sign
      norm_num at hh_sign
    have hk_14 : k = 1 ∨ k = 4 := by omega
    rcases hk_14 with hk1 | hk4
    · exact ⟨true, r, hgi₀, fun m => by simpa [hk1] using hgf m⟩
    · exact ⟨false, r, hgi₀, fun m => by simpa [hk4] using hgf m⟩
  let enc : (Subgroup.zpowers x).normalizer → Bool × Fin 5 := fun g =>
    ((hconj_data g).choose, (hconj_data g).choose_spec.choose)
  have henc_inj : Function.Injective enc := by
    intro g₁ g₂ heq
    have hb : (hconj_data g₁).choose = (hconj_data g₂).choose := congrArg Prod.fst heq
    have hr : (hconj_data g₁).choose_spec.choose = (hconj_data g₂).choose_spec.choose :=
      congrArg Prod.snd heq
    have hs1 := (hconj_data g₁).choose_spec.choose_spec
    have hs2 := (hconj_data g₂).choose_spec.choose_spec
    apply Subtype.ext; apply Subtype.ext; refine Equiv.ext fun j => ?_
    rcases hmem_O_or j with rfl | ⟨m, rfl⟩
    · exact hs1.1.trans hs2.1.symm
    · rw [hs1.2 m, hs2.2 m]
      have hval : (hconj_data g₁).choose_spec.choose.val = (hconj_data g₂).choose_spec.choose.val :=
        congrArg Fin.val hr
      congr 1; ext; dsimp only; rw [hval, hb]
  have hle : Nat.card (Subgroup.zpowers x).normalizer ≤ Nat.card (Bool × Fin 5) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective enc henc_inj
  have h10 : Nat.card (Bool × Fin 5) = 10 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Helper: if `K ≤ A₆` has a unique (normal) Sylow `5`-subgroup of order `5`, then `|K| ≤ 10`. -/
private theorem card_le_ten_of_unique_sylow5
    (K : Subgroup (alternatingGroup (Fin 6)))
    (P : Sylow 5 K) (hP_card : Nat.card P = 5) (hP_norm : P.toSubgroup.Normal) :
    Nat.card K ≤ 10 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let Q : Subgroup (alternatingGroup (Fin 6)) := P.toSubgroup.map K.subtype
  have hQ_card : Nat.card Q = 5 := by
    rw [← hP_card]
    exact Nat.card_congr (Subgroup.equivMapOfInjective P.toSubgroup K.subtype Subtype.val_injective).symm
  haveI : IsCyclic Q := isCyclic_of_prime_card hQ_card
  obtain ⟨⟨x, hxQ⟩, hxgen⟩ := ‹IsCyclic Q›.exists_generator
  have hQ_eq : Q = Subgroup.zpowers x := by
    ext y
    constructor
    · intro hy
      rcases hxgen ⟨y, hy⟩ with ⟨n, hn⟩
      exact ⟨n, by simpa using congrArg Subtype.val hn⟩
    · rintro ⟨n, rfl⟩
      exact Q.zpow_mem hxQ n
  have hx_ord : orderOf x = 5 := by
    rw [← Nat.card_zpowers, ← hQ_eq, hQ_card]
  have hK_le : K ≤ (Subgroup.zpowers x).normalizer := by
    intro k hk
    rw [← hQ_eq, Subgroup.mem_normalizer_iff]
    intro y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨k, hk⟩ * p * ⟨k, hk⟩⁻¹, hP_norm.conj_mem p hp ⟨k, hk⟩, ?_⟩
      rfl
    · rintro ⟨p, hp, hpeq⟩
      have hy : y = k⁻¹ * p.1 * k := by
        have := congrArg (fun z => k⁻¹ * z * k) hpeq
        simpa [mul_assoc] using this.symm
      refine ⟨⟨k, hk⟩⁻¹ * p * ⟨k, hk⟩, ?_, hy.symm⟩
      have hconj := hP_norm.conj_mem p hp ⟨k, hk⟩⁻¹
      simpa using hconj
  have hle1 : Nat.card K ≤ Nat.card (Subgroup.zpowers x).normalizer :=
    Subgroup.card_le_of_le hK_le
  exact le_trans hle1 (normalizer_order5_card_le_ten x hx_ord)

/-- Helper: compute `n.factorization p = 1` from `p ∣ n` and `¬ p^2 ∣ n`. -/
private theorem factorization_eq_one_of_dvd {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h1 : p ∣ n) (h2 : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hge : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn h1
  have hlt : ¬ 2 ≤ n.factorization p := fun h => h2 ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

/-- No subgroup of `A₆` has order `15`, `20`, `40`, or `45`. -/
private theorem no_subgroup_A6_card_15_20_40_45
    (K : Subgroup (alternatingGroup (Fin 6)))
    (hK : Nat.card K = 15 ∨ Nat.card K = 20 ∨ Nat.card K = 40 ∨ Nat.card K = 45) : False := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Sylow 5 K := Sylow.nonempty.some
  have hfact : (Nat.card K).factorization 5 = 1 := by
    rcases hK with h | h | h | h <;> rw [h] <;>
      exact factorization_eq_one_of_dvd (by decide) (by decide) (by decide) (by decide)
  have hP_card : Nat.card P = 5 := by
    have h1 := P.card_eq_multiplicity
    rw [h1, hfact, pow_one]
  have hmod : Nat.card (Sylow 5 K) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 K
  have hdvd : Nat.card (Sylow 5 K) ∣ P.index := by
    have h1 := Sylow.card_eq_index_normalizer P
    have h2 : P.normalizer.index ∣ P.index := Subgroup.index_dvd_of_le Subgroup.le_normalizer
    rwa [← h1] at h2
  have hP_idx : P.index = 3 ∨ P.index = 4 ∨ P.index = 8 ∨ P.index = 9 := by
    have hm := Subgroup.card_mul_index P.toSubgroup
    rw [hP_card] at hm
    rcases hK with h | h | h | h <;> rw [h] at hm <;> omega
  have hns : Nat.card (Sylow 5 K) = 1 := by
    have hmod' : Nat.card (Sylow 5 K) % 5 = 1 := hmod
    generalize hm : Nat.card (Sylow 5 K) = m at hdvd hmod'
    rcases hP_idx with h | h | h | h <;> rw [h] at hdvd <;>
    · have hle : m ≤ 9 := le_trans (Nat.le_of_dvd (by decide) hdvd) (by decide)
      have hmod0 : _ % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
      interval_cases m <;> omega
  haveI : Subsingleton (Sylow 5 K) := ⟨fun a b => by
    rcases Nat.card_eq_one_iff_exists.mp hns with ⟨x, hx⟩; rw [hx a, hx b]⟩
  have hnorm : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
  have hle10 := card_le_ten_of_unique_sylow5 K P hP_card hnorm
  rcases hK with h | h | h | h <;> omega

/-- No subgroup of `A₆` has order `30`. -/
private theorem no_subgroup_A6_card_30
    (K : Subgroup (alternatingGroup (Fin 6))) (hK : Nat.card K = 30) : False := by
  classical
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  -- Sylow 5 analysis: n₅ ∈ {1, 6}; n₅ = 1 impossible by normalizer bound
  let P₀ : Sylow 5 K := Sylow.nonempty.some
  have hP_card : ∀ P : Sylow 5 K, Nat.card P = 5 := fun P => by
    have h1 := P.card_eq_multiplicity
    have hf : (Nat.card K).factorization 5 = 1 := by
      rw [hK]; exact factorization_eq_one_of_dvd (by decide) (by decide) (by decide) (by decide)
    rw [h1, hf, pow_one]
  have hP₀_idx : P₀.index = 6 := by
    have hm := Subgroup.card_mul_index P₀.toSubgroup
    rw [hP_card P₀, hK] at hm; omega
  have hn5_mod : Nat.card (Sylow 5 K) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 K
  have hn5_dvd : Nat.card (Sylow 5 K) ∣ 6 := by
    have h1 := Sylow.card_eq_index_normalizer P₀
    have h2 : P₀.normalizer.index ∣ P₀.index := Subgroup.index_dvd_of_le Subgroup.le_normalizer
    rw [hP₀_idx] at h2; rwa [← h1] at h2
  have hn5_16 : Nat.card (Sylow 5 K) = 1 ∨ Nat.card (Sylow 5 K) = 6 := by
    have hmod' : Nat.card (Sylow 5 K) % 5 = 1 := hn5_mod
    have hle : Nat.card (Sylow 5 K) ≤ 6 := Nat.le_of_dvd (by decide) hn5_dvd
    omega
  have hn5 : Nat.card (Sylow 5 K) = 6 := by
    rcases hn5_16 with h1 | h6
    · exfalso
      haveI : Subsingleton (Sylow 5 K) := ⟨fun a b => by
        rcases Nat.card_eq_one_iff_exists.mp h1 with ⟨x, hx⟩; rw [hx a, hx b]⟩
      have hle10 := card_le_ten_of_unique_sylow5 K P₀ (hP_card P₀) (Sylow.normal_of_subsingleton P₀)
      omega
    · exact h6
  -- Sylow 3 analysis: n₃ ∈ {1, 10}; n₃ = 1 gives a subgroup of order 15, impossible!
  let Q₀ : Sylow 3 K := Sylow.nonempty.some
  have hQ_card : ∀ Q : Sylow 3 K, Nat.card Q = 3 := fun Q => by
    have h1 := Q.card_eq_multiplicity
    have hf : (Nat.card K).factorization 3 = 1 := by
      rw [hK]; exact factorization_eq_one_of_dvd (by decide) (by decide) (by decide) (by decide)
    rw [h1, hf, pow_one]
  have hQ₀_idx : Q₀.index = 10 := by
    have hm := Subgroup.card_mul_index Q₀.toSubgroup
    rw [hQ_card Q₀, hK] at hm; omega
  have hn3_mod : Nat.card (Sylow 3 K) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 K
  have hn3_dvd : Nat.card (Sylow 3 K) ∣ 10 := by
    have h1 := Sylow.card_eq_index_normalizer Q₀
    have h2 : Q₀.normalizer.index ∣ Q₀.index := Subgroup.index_dvd_of_le Subgroup.le_normalizer
    rw [hQ₀_idx] at h2; rwa [← h1] at h2
  have hn3_cases : Nat.card (Sylow 3 K) = 1 ∨ Nat.card (Sylow 3 K) = 10 := by
    have hmod' : Nat.card (Sylow 3 K) % 3 = 1 := hn3_mod
    have hle : Nat.card (Sylow 3 K) ≤ 10 := Nat.le_of_dvd (by decide) hn3_dvd
    have hmod0 : 10 % Nat.card (Sylow 3 K) = 0 := Nat.mod_eq_zero_of_dvd hn3_dvd
    generalize hm : Nat.card (Sylow 3 K) = m at hmod' hle hmod0
    interval_cases m <;> omega
  have hn3 : Nat.card (Sylow 3 K) = 10 := by
    rcases hn3_cases with h1 | h10
    · exfalso
      haveI : Subsingleton (Sylow 3 K) := ⟨fun a b => by
        rcases Nat.card_eq_one_iff_exists.mp h1 with ⟨x, hx⟩; rw [hx a, hx b]⟩
      haveI : Q₀.toSubgroup.Normal := Sylow.normal_of_subsingleton Q₀
      -- Build subgroup P₀ ⊔ Q₀ of order 15 inside K, map to A₆
      let L : Subgroup K := P₀.toSubgroup ⊔ Q₀.toSubgroup
      have hinf : P₀.toSubgroup ⊓ Q₀.toSubgroup = ⊥ := by
        rw [Subgroup.eq_bot_iff_card]
        have hd5 : Nat.card ↥(P₀.toSubgroup ⊓ Q₀.toSubgroup) ∣ 5 := by
          have hd := Subgroup.card_dvd_of_le (H := P₀.toSubgroup ⊓ Q₀.toSubgroup) (K := P₀.toSubgroup) inf_le_left
          have h5 : Nat.card P₀.toSubgroup = 5 := hP_card P₀
          rwa [h5] at hd
        have hd3 : Nat.card ↥(P₀.toSubgroup ⊓ Q₀.toSubgroup) ∣ 3 := by
          have hd := Subgroup.card_dvd_of_le (H := P₀.toSubgroup ⊓ Q₀.toSubgroup) (K := Q₀.toSubgroup) inf_le_right
          have h3 : Nat.card Q₀.toSubgroup = 3 := hQ_card Q₀
          rwa [h3] at hd
        have h1' : Nat.card ↥(P₀.toSubgroup ⊓ Q₀.toSubgroup) ∣ Nat.gcd 5 3 := Nat.dvd_gcd hd5 hd3
        exact Nat.eq_one_of_dvd_one h1'
      have hL_card : Nat.card L = 15 := by
        have hprod : Nat.card L = Nat.card P₀ * Nat.card Q₀ := by
          let φ : P₀.toSubgroup × Q₀.toSubgroup → L := fun pq =>
            ⟨pq.1.1 * pq.2.1, L.mul_mem
              ((le_sup_left : P₀.toSubgroup ≤ P₀.toSubgroup ⊔ Q₀.toSubgroup) pq.1.2)
              ((le_sup_right : Q₀.toSubgroup ≤ P₀.toSubgroup ⊔ Q₀.toSubgroup) pq.2.2)⟩
          have hφ_bij : Function.Bijective φ := by
            constructor
            · intro ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩ heq
              have hval : p₁ * q₁ = p₂ * q₂ := congrArg Subtype.val heq
              have hmem : p₂⁻¹ * p₁ = q₂ * q₁⁻¹ := by
                calc p₂⁻¹ * p₁ = p₂⁻¹ * (p₁ * q₁) * q₁⁻¹ := by group
                  _ = p₂⁻¹ * (p₂ * q₂) * q₁⁻¹ := by rw [hval]
                  _ = q₂ * q₁⁻¹ := by group
              have hbot_mem : p₂⁻¹ * p₁ ∈ P₀.toSubgroup ⊓ Q₀.toSubgroup :=
                ⟨P₀.toSubgroup.mul_mem (P₀.toSubgroup.inv_mem hp₂) hp₁,
                 hmem ▸ Q₀.toSubgroup.mul_mem hq₂ (Q₀.toSubgroup.inv_mem hq₁)⟩
              rw [hinf, Subgroup.mem_bot] at hbot_mem
              have hp_eq : p₁ = p₂ := by
                calc p₁ = p₂ * (p₂⁻¹ * p₁) := by group
                  _ = p₂ * 1 := by rw [hbot_mem]
                  _ = p₂ := mul_one p₂
              have hq_eq : q₁ = q₂ := mul_left_cancel (hp_eq ▸ hval)
              exact Prod.ext (Subtype.ext hp_eq) (Subtype.ext hq_eq)
            · rintro ⟨x, hx⟩
              have hmem_mul : x ∈ (P₀.toSubgroup : Set K) * (Q₀.toSubgroup : Set K) := by
                rw [← Subgroup.mul_normal P₀.toSubgroup Q₀.toSubgroup]; exact hx
              rcases Set.mem_mul.mp hmem_mul with ⟨p, hp, q, hq, rfl⟩
              exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩
          rw [← Nat.card_prod]
          exact (Nat.card_congr (Equiv.ofBijective φ hφ_bij)).symm
        rw [hprod, hP_card P₀, hQ_card Q₀]
      let L' : Subgroup (alternatingGroup (Fin 6)) := L.map K.subtype
      have hL'_card : Nat.card L' = 15 := by
        rw [← hL_card]
        exact Nat.card_congr (Subgroup.equivMapOfInjective L K.subtype Subtype.val_injective).symm
      exact no_subgroup_A6_card_15_20_40_45 L' (Or.inl hL'_card)
    · exact h10
  -- Element count: 6 * 4 = 24 elements of order 5 + 10 * 2 = 20 elements of order 3 > 30!
  let S5 : Finset K := Finset.univ.biUnion (fun P : Sylow 5 K =>
    (Finset.univ.filter (· ∈ P.toSubgroup)).erase 1)
  let S3 : Finset K := Finset.univ.biUnion (fun Q : Sylow 3 K =>
    (Finset.univ.filter (· ∈ Q.toSubgroup)).erase 1)
  have hS5_card : S5.card = 24 := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ P : Sylow 5 K, ((Finset.univ.filter (· ∈ P.toSubgroup)).erase 1).card = 4 := by
        intro P
        have h1 : (1 : K) ∈ Finset.univ.filter (· ∈ P.toSubgroup) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ 1, P.toSubgroup.one_mem⟩
        rw [Finset.card_erase_of_mem h1]
        have hc : (Finset.univ.filter (· ∈ P.toSubgroup)).card = 5 := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hP_card P
        omega
      rw [Finset.sum_congr rfl (fun P _ => hterm P), Finset.sum_const, smul_eq_mul,
          Finset.card_univ, ← Nat.card_eq_fintype_card, hn5]
    · intro P₁ _ P₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro g hg1 hg2
      have h1ne : g ≠ 1 := (Finset.mem_erase.mp hg1).1
      have hgP1 : g ∈ P₁.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hg1).2).2
      have hgP2 : g ∈ P₂.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hg2).2).2
      have hord : orderOf g = 5 := by
        have hdvd : orderOf g ∣ 5 := by
          have h1 : orderOf (⟨g, hgP1⟩ : P₁.toSubgroup) ∣ Nat.card P₁.toSubgroup := orderOf_dvd_natCard _
          rw [← Subgroup.orderOf_coe (⟨g, hgP1⟩ : P₁.toSubgroup)] at h1
          exact (hP_card P₁) ▸ h1
        rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h | h
        · exfalso; exact h1ne (orderOf_eq_one_iff.mp h)
        · exact h
      have hle1 : Subgroup.zpowers g ≤ P₁.toSubgroup := Subgroup.zpowers_le.mpr hgP1
      have hle2 : Subgroup.zpowers g ≤ P₂.toSubgroup := Subgroup.zpowers_le.mpr hgP2
      have hzp_card : Nat.card (Subgroup.zpowers g) = 5 := by rw [Nat.card_zpowers, hord]
      have heq1 : Subgroup.zpowers g = P₁.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge hle1 (by rw [hzp_card, hP_card P₁])
      have heq2 : Subgroup.zpowers g = P₂.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge hle2 (by rw [hzp_card, hP_card P₂])
      exact hne (Sylow.ext (by rw [← heq1, heq2]))
  have hS3_card : S3.card = 20 := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ Q : Sylow 3 K, ((Finset.univ.filter (· ∈ Q.toSubgroup)).erase 1).card = 2 := by
        intro Q
        have h1 : (1 : K) ∈ Finset.univ.filter (· ∈ Q.toSubgroup) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ 1, Q.toSubgroup.one_mem⟩
        rw [Finset.card_erase_of_mem h1]
        have hc : (Finset.univ.filter (· ∈ Q.toSubgroup)).card = 3 := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hQ_card Q
        omega
      rw [Finset.sum_congr rfl (fun Q _ => hterm Q), Finset.sum_const, smul_eq_mul,
          Finset.card_univ, ← Nat.card_eq_fintype_card, hn3]
    · intro Q₁ _ Q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro g hg1 hg2
      have h1ne : g ≠ 1 := (Finset.mem_erase.mp hg1).1
      have hgQ1 : g ∈ Q₁.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hg1).2).2
      have hgQ2 : g ∈ Q₂.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hg2).2).2
      have hord : orderOf g = 3 := by
        have hdvd : orderOf g ∣ 3 := by
          have h1 : orderOf (⟨g, hgQ1⟩ : Q₁.toSubgroup) ∣ Nat.card Q₁.toSubgroup := orderOf_dvd_natCard _
          rw [← Subgroup.orderOf_coe (⟨g, hgQ1⟩ : Q₁.toSubgroup)] at h1
          exact (hQ_card Q₁) ▸ h1
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h | h
        · exfalso; exact h1ne (orderOf_eq_one_iff.mp h)
        · exact h
      have hzp_card : Nat.card (Subgroup.zpowers g) = 3 := by rw [Nat.card_zpowers, hord]
      have heq1 : Subgroup.zpowers g = Q₁.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgQ1) (by rw [hzp_card, hQ_card Q₁])
      have heq2 : Subgroup.zpowers g = Q₂.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgQ2) (by rw [hzp_card, hQ_card Q₂])
      exact hne (Sylow.ext (by rw [← heq1, heq2]))
  have hdisj : Disjoint S5 S3 := by
    rw [Finset.disjoint_left]
    intro g hg5 hg3
    rcases Finset.mem_biUnion.mp hg5 with ⟨P, _, hgP⟩
    rcases Finset.mem_biUnion.mp hg3 with ⟨Q, _, hgQ⟩
    have h1ne : g ≠ 1 := (Finset.mem_erase.mp hgP).1
    have hp5 : orderOf g ∣ 5 := by
      have hgP1 : g ∈ P.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hgP).2).2
      have h1 : orderOf (⟨g, hgP1⟩ : P.toSubgroup) ∣ Nat.card P.toSubgroup := orderOf_dvd_natCard _
      rw [← Subgroup.orderOf_coe (⟨g, hgP1⟩ : P.toSubgroup)] at h1
      exact (hP_card P) ▸ h1
    have hq3 : orderOf g ∣ 3 := by
      have hgQ1 : g ∈ Q.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hgQ).2).2
      have h1 : orderOf (⟨g, hgQ1⟩ : Q.toSubgroup) ∣ Nat.card Q.toSubgroup := orderOf_dvd_natCard _
      rw [← Subgroup.orderOf_coe (⟨g, hgQ1⟩ : Q.toSubgroup)] at h1
      exact (hQ_card Q) ▸ h1
    have h1 : orderOf g ∣ Nat.gcd 5 3 := Nat.dvd_gcd hp5 hq3
    exact h1ne (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one h1))
  have hle : (S5 ∪ S3).card ≤ Fintype.card K := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hS5_card, hS3_card, ← Nat.card_eq_fintype_card, hK] at hle
  omega

/-- Exact set of proper subgroup indices of `A₆`. -/
def A6_proper_indices : Finset ℕ :=
  {6, 10, 15, 20, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360}

/-- Every proper subgroup of `A₆` has index in `A6_proper_indices`. -/
theorem alternatingGroup_fin6_proper_index_mem
    (K : Subgroup (alternatingGroup (Fin 6))) (hK : K ≠ ⊤) :
    K.index ∈ A6_proper_indices := by
  have hge6 : 6 ≤ K.index := alternatingGroup_fin6_index_ge_six K hK
  have hmul : K.index * Nat.card K = 360 := by
    rw [← alternatingGroup_fin6_card]; exact Subgroup.index_mul_card K
  have hdvd : K.index ∣ 360 := ⟨Nat.card K, hmul.symm⟩
  have hmem360 : K.index ∈ mulList (primePowList 2 3) (mulList (primePowList 3 2) (primePowList 5 1)) := by
    have h360 : (360 : ℕ) = 2 ^ 3 * (3 ^ 2 * 5 ^ 1) := by decide
    rw [h360] at hdvd
    exact mem_mulList_of_dvd (fun _ h => mem_primePowList (by decide) h)
      (fun _ h => mem_mulList_of_dvd (fun _ h1 => mem_primePowList (by decide) h1)
        (fun _ h2 => mem_primePowList (by decide) h2) h) hdvd
  have hcases : K.index ∈ A6_proper_indices ∨
      K.index ∈ ({8, 9, 12, 18, 24} : Finset ℕ) := by
    have hall : ∀ d ∈ mulList (primePowList 2 3) (mulList (primePowList 3 2) (primePowList 5 1)),
        6 ≤ d → d ∈ A6_proper_indices ∨ d ∈ ({8, 9, 12, 18, 24} : Finset ℕ) := by decide
    exact hall K.index hmem360 hge6
  rcases hcases with h | hbad
  · exact h
  · exfalso
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbad
    rcases hbad with h | h | h | h | h
    · rw [h] at hmul; exact no_subgroup_A6_card_15_20_40_45 K (Or.inr (Or.inr (Or.inr (by omega))))
    · rw [h] at hmul; exact no_subgroup_A6_card_15_20_40_45 K (Or.inr (Or.inr (Or.inl (by omega))))
    · rw [h] at hmul; exact no_subgroup_A6_card_30 K (by omega)
    · rw [h] at hmul; exact no_subgroup_A6_card_15_20_40_45 K (Or.inr (Or.inl (by omega)))
    · rw [h] at hmul; exact no_subgroup_A6_card_15_20_40_45 K (Or.inl (by omega))

/-- Exact `A₆` Coset-Fiber certificate: `Σ(A₆) = 11/20`, `Σ(A₆) · Φ(4) = 77/80 < 1`. -/
theorem cert_A6 :
    ∀ r ∈ Finset.Icc 1 4,
      (∑ d ∈ A6_proper_indices, (1 : ℚ) / (d : ℚ)) * phiSum 4 r < (r : ℚ) := by
  intro r hr
  refine nat_cert_to_rat (N := 360) (by decide) (by decide) ?_
  rw [Finset.mem_Icc] at hr
  obtain ⟨hr1, hr4⟩ := hr
  interval_cases r <;> decide

/-- A normal subgroup isomorphic to A₆ and quotient order dividing four suffice. -/
theorem almost_simple_A6_satisfiesHS.{u, v}
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    (e : N ≃* alternatingGroup (Fin 6))
    (hdvd : Nat.card (G ⧸ N) ∣ 4) :
    SatisfiesHS.{u, v} G := by
  have hQ_ss : IsSupersolvable (G ⧸ N) := isSupersolvable_of_card_dvd_four (G ⧸ N) hdvd
  have hQ : SatisfiesHS.{u, v} (G ⧸ N) := satisfiesHS_of_isSupersolvable hQ_ss
  refine coset_fiber_criterion_of_dvd N hQ 4 (by decide) hdvd A6_proper_indices ?_ cert_A6
  intro K hK
  have hK' : K.map e.toMonoidHom ≠ ⊤ := by
    intro htop
    apply hK
    ext x
    simp only [Subgroup.mem_top, iff_true]
    have hx : e x ∈ K.map e.toMonoidHom := by rw [htop]; trivial
    rcases hx with ⟨y, hy, hyx⟩
    exact (e.injective hyx) ▸ hy
  have hidx : K.index = (K.map e.toMonoidHom).index := (Subgroup.index_map_equiv K e).symm
  rw [hidx]
  exact alternatingGroup_fin6_proper_index_mem (K.map e.toMonoidHom) hK'

-- ==============================================================================
-- SECTION 2: GENERAL RANKIN DIVISOR-TAIL BOUND & PURE-RATIONAL CERTIFIER
-- ==============================================================================

/-- Multiplicative Euler-product identity over `N.divisors`. -/
theorem sum_divisors_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0)
    (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b) :
    ∑ d ∈ N.divisors, f d =
      ∏ p ∈ N.primeFactors, ∑ k ∈ Finset.range (N.factorization p + 1), f (p ^ k) := by
  induction hn : N.primeFactors.card generalizing N with
  | zero =>
    have hN1 : N = 1 := by
      by_contra hne1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
      have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hN⟩
      have hpos : 0 < N.primeFactors.card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    subst hN1
    simp [hf1]
  | succ m ih =>
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < N.primeFactors.card)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    let e : ℕ := N.factorization p
    have he_pos : 0 < e := hp.factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors hp_mem)
    let A : ℕ := p ^ e
    have hA_dvd : A ∣ N := Nat.ordProj_dvd N p
    let B : ℕ := N / A
    have hAB : A * B = N := Nat.mul_div_cancel' hA_dvd
    have hB_ne : B ≠ 0 := by intro hB0; rw [hB0, mul_zero] at hAB; exact hN hAB.symm
    have hp_not_dvd_B : ¬ p ∣ B := by
      intro hpd
      have hdvd1 : p ^ (e + 1) ∣ N := by
        rcases hpd with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        calc N = A * B := hAB.symm
          _ = p ^ e * (p * c) := by rw [hc]
          _ = p ^ (e + 1) * c := by rw [pow_succ]; ring
      have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization hN).mp hdvd1
      omega
    have hcop : A.Coprime B := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_B).pow_left e
    have hB_pf : B.primeFactors = N.primeFactors.erase p := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_erase]
      constructor
      · rintro ⟨hq, hqB, _⟩
        refine ⟨fun hqp => hp_not_dvd_B (hqp ▸ hqB), hq, dvd_trans hqB ⟨A, by rw [mul_comm, hAB]⟩, hN⟩
      · rintro ⟨hqp, hq, hqN, _⟩
        refine ⟨hq, ?_, hB_ne⟩
        rw [← hAB] at hqN
        rcases hq.dvd_mul.mp hqN with hqA | hqB
        · exfalso; exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqA))
        · exact hqB
    have hB_card : B.primeFactors.card = m := by
      rw [hB_pf, Finset.card_erase_of_mem hp_mem, hn]; omega
    have hB_fac : ∀ q ∈ B.primeFactors, B.factorization q = N.factorization q := by
      intro q hq
      have hqp : q ≠ p := (Finset.mem_erase.mp (hB_pf ▸ hq)).1
      rw [← hAB, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hB_ne, Finsupp.add_apply]
      have hAq : A.factorization q = 0 := by
        change (p ^ e).factorization q = 0
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization,
            Finsupp.single_eq_of_ne hqp, mul_zero]
      rw [hAq, zero_add]
    -- Bijection A.divisors ×ˢ B.divisors ≃ (A * B).divisors
    have hsum_mul : ∑ d ∈ N.divisors, f d = (∑ a ∈ A.divisors, f a) * (∑ b ∈ B.divisors, f b) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine (Finset.sum_bij (fun ab _ => ab.1 * ab.2) ?_ ?_ ?_ ?_).symm
      · rintro ⟨a, b⟩ hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        rw [Nat.mem_divisors] at ha hb ⊢
        exact ⟨hAB ▸ mul_dvd_mul ha.1 hb.1, hN⟩
      · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        dsimp only at heq
        rcases Finset.mem_product.mp h1 with ⟨ha1, hb1⟩
        rcases Finset.mem_product.mp h2 with ⟨ha2, hb2⟩
        have hda1 : a₁ ∣ A := (Nat.mem_divisors.mp ha1).1
        have hdb1 : b₁ ∣ B := (Nat.mem_divisors.mp hb1).1
        have hda2 : a₂ ∣ A := (Nat.mem_divisors.mp ha2).1
        have hdb2 : b₂ ∣ B := (Nat.mem_divisors.mp hb2).1
        have hcop12 : a₁.Coprime b₂ := hcop.coprime_dvd_left hda1 |>.coprime_dvd_right hdb2
        have hcop21 : a₂.Coprime b₁ := hcop.coprime_dvd_left hda2 |>.coprime_dvd_right hdb1
        have ha1_dvd_a2 : a₁ ∣ a₂ := hcop12.dvd_of_dvd_mul_right ⟨b₁, heq.symm⟩
        have ha2_dvd_a1 : a₂ ∣ a₁ := hcop21.dvd_of_dvd_mul_right ⟨b₂, heq⟩
        have ha_eq : a₁ = a₂ := Nat.dvd_antisymm ha1_dvd_a2 ha2_dvd_a1
        have ha1_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos hda1 (pow_pos hp.pos e)
        have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left ha1_pos (ha_eq ▸ heq)
        exact Prod.ext ha_eq hb_eq
      · intro d hd
        rw [Nat.mem_divisors, ← hAB] at hd
        obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd.1
        refine ⟨(a, b), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, pow_ne_zero e hp.ne_zero⟩,
          Nat.mem_divisors.mpr ⟨hb, hB_ne⟩⟩, rfl⟩
      · rintro ⟨a, b⟩ hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        exact (hfmul a b (hcop.coprime_dvd_left (Nat.mem_divisors.mp ha).1 |>.coprime_dvd_right
          (Nat.mem_divisors.mp hb).1)).symm
    have hsum_A : ∑ a ∈ A.divisors, f a = ∑ k ∈ Finset.range (e + 1), f (p ^ k) := by
      change ∑ a ∈ (p ^ e).divisors, f a = _
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      rfl
    rw [hsum_mul, hsum_A, ih hB_ne hB_card]
    have hprod_eq :
        ∏ q ∈ B.primeFactors, ∑ k ∈ Finset.range (B.factorization q + 1), f (q ^ k) =
        ∏ q ∈ N.primeFactors.erase p, ∑ k ∈ Finset.range (N.factorization q + 1), f (q ^ k) := by
      rw [← hB_pf]
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [hB_fac q hq]
    rw [hprod_eq]
    exact Finset.mul_prod_erase N.primeFactors
      (fun q => ∑ k ∈ Finset.range (N.factorization q + 1), f (q ^ k)) hp_mem

/-- Exact finite-exponent Rankin divisor-tail bound for arbitrary `0 < α < 1`. -/
theorem rankin_divisor_tail_finite {N P : ℕ} (hN : N ≠ 0) (hP : 1 ≤ P)
    {α : ℝ} (hα0 : 0 < α) :
    (∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ)) ≤
      (P : ℝ) ^ (-α) *
        ∏ p ∈ N.primeFactors,
          ∑ k ∈ Finset.range (N.factorization p + 1), ((p : ℝ) ^ (-(1 - α))) ^ k := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hstep1 :
      (∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ)) ≤
      (P : ℝ) ^ (-α) * ∑ d ∈ N.divisors, (d : ℝ) ^ (-(1 - α)) := by
    rw [Finset.mul_sum]
    calc
      ∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ)
          ≤ ∑ d ∈ N.divisors.filter (P ≤ ·), (P : ℝ) ^ (-α) * (d : ℝ) ^ (-(1 - α)) := by
            apply Finset.sum_le_sum
            intro d hd
            have hdP : P ≤ d := (Finset.mem_filter.mp hd).2
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have hle_d : (P : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdP
            have hsplit : (1 : ℝ) / (d : ℝ) = (d : ℝ) ^ (-α) * (d : ℝ) ^ (-(1 - α)) := by
              rw [← Real.rpow_add hd_pos]
              have hexp : -α + -(1 - α) = (-1 : ℝ) := by ring
              rw [hexp, Real.rpow_neg_one, one_div]
            rw [hsplit]
            have hpow_le : (d : ℝ) ^ (-α) ≤ (P : ℝ) ^ (-α) :=
              Real.rpow_le_rpow_of_nonpos hP_pos hle_d (by linarith)
            exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (le_of_lt hd_pos) _)
      _ ≤ ∑ d ∈ N.divisors, (P : ℝ) ^ (-α) * (d : ℝ) ^ (-(1 - α)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro d _ _
            exact mul_nonneg (Real.rpow_nonneg (le_of_lt hP_pos) _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  have hmul : ∑ d ∈ N.divisors, (d : ℝ) ^ (-(1 - α)) =
      ∏ p ∈ N.primeFactors,
        ∑ k ∈ Finset.range (N.factorization p + 1), ((p : ℝ) ^ (-(1 - α))) ^ k := by
    have h := sum_divisors_eq_prod_primeFactors hN (fun d => (d : ℝ) ^ (-(1 - α)))
      (by simp) (fun a b _ => by dsimp only; rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)])
    rw [h]
    refine Finset.prod_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p),
        mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  rw [← hmul]
  exact hstep1

/-- **General Rankin Divisor-Tail Bound (Infinite Geometric Product):**
For any `N ≥ 1`, `P ≥ 1`, and `0 < α < 1`,
`∑_{d | N, d ≥ P} 1/d ≤ P^(-α) · ∏_{p | N} (1 - p^(-(1 - α)))⁻¹`. -/
theorem rankin_divisor_tail_bound {N P : ℕ} (hN : N ≠ 0) (hP : 1 ≤ P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ)) ≤
      (P : ℝ) ^ (-α) *
        ∏ p ∈ N.primeFactors, (1 - (p : ℝ) ^ (-(1 - α)))⁻¹ := by
  refine le_trans (rankin_divisor_tail_finite hN hP hα0) ?_
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg P) _
  refine mul_le_mul_of_nonneg_left ?_ hP_nn
  refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ =>
    pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) k) ?_
  intro p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set x : ℝ := (p : ℝ) ^ (-(1 - α))
  have hx_nn : 0 ≤ x := Real.rpow_nonneg (le_of_lt hp_pos) _
  have hx_lt1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have h1mx : 0 < 1 - x := by linarith
  have hgeom : (∑ k ∈ Finset.range (N.factorization p + 1), x ^ k) * (1 - x) =
      1 - x ^ (N.factorization p + 1) := by
    have h1 := geom_sum_mul_neg x (N.factorization p + 1)
    linarith
  have hle1 : (∑ k ∈ Finset.range (N.factorization p + 1), x ^ k) * (1 - x) ≤ 1 := by
    rw [hgeom]; linarith [pow_nonneg hx_nn (N.factorization p + 1)]
  rw [← one_div, le_div_iff₀ h1mx]
  exact hle1

/-- Hybrid rational factor bound for a prime power `p ^ e` with rational upper bound `qp ≥ p^(-(1-α))`. -/
def hybridFactor (e : ℕ) (qp : ℚ) : ℚ :=
  match e with
  | 0 => 1
  | 1 => 1 + qp
  | 2 => 1 + qp + qp ^ 2
  | 3 => 1 + qp + qp ^ 2 + qp ^ 3
  | _ => (1 - qp)⁻¹

/-- **Pure-Rational Hybrid Rankin Certifier:**
Verifies `∑_{d | N, d ≥ P} 1/d ≤ R * ∏ hybridFactor e qp` using ONLY rational/integer checks. -/
theorem rankin_hybrid_rat_cert {a b N P : ℕ} {R : ℚ} {facs : List (ℕ × ℕ × ℚ)}
    (ha : 0 < a) (hab : a < b) (hP : 1 ≤ P)
    (hR0 : 0 ≤ R) (hRP : (1 : ℚ) ≤ R ^ b * (P : ℚ) ^ a)
    (hnodup : (facs.map Prod.fst).Nodup)
    (hfacs : ∀ x ∈ facs, x.1.Prime ∧ 0 < x.2.1 ∧ 0 ≤ x.2.2 ∧ x.2.2 < 1 ∧
      (1 : ℚ) ≤ x.2.2 ^ b * (x.1 : ℚ) ^ (b - a))
    (hN_eq : N = (facs.map (fun x => x.1 ^ x.2.1)).prod) :
    (∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ)) ≤
      ((R * (facs.map (fun x => hybridFactor x.2.1 x.2.2)).prod : ℚ) : ℝ) := by
  have hb_pos : 0 < b := by omega
  have hb_real : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hN_pos : 0 < N := by
    rw [hN_eq]
    refine List.prod_pos fun y hy => ?_
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact pow_pos (hfacs x hx).1.pos _
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  let α : ℝ := (a : ℝ) / (b : ℝ)
  have hα0 : 0 < α := div_pos (by exact_mod_cast ha) hb_real
  -- Helper: q ≥ m^(-c/b) from 1 ≤ q^b * m^c
  have hpow_bound : ∀ (m c : ℕ) (q : ℚ), 1 ≤ m → 0 ≤ q →
      (1 : ℚ) ≤ q ^ b * (m : ℚ) ^ c → (m : ℝ) ^ (-((c : ℝ) / (b : ℝ))) ≤ (q : ℝ) := by
    intro m c q hm hq0 hqm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlhs_nn : 0 ≤ (m : ℝ) ^ (-((c : ℝ) / (b : ℝ))) := Real.rpow_nonneg (le_of_lt hm_pos) _
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
    have hqm_r : (1 : ℝ) ≤ (q : ℝ) ^ b * (m : ℝ) ^ c := by exact_mod_cast hqm
    have hpow_le : ((m : ℝ) ^ (-((c : ℝ) / (b : ℝ)))) ^ b ≤ (q : ℝ) ^ b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm_pos)]
      have hexp : -((c : ℝ) / (b : ℝ)) * (b : ℝ) = -(c : ℝ) := by field_simp [ne_of_gt hb_real]
      rw [hexp, Real.rpow_neg (le_of_lt hm_pos), Real.rpow_natCast]
      have hmc_pos : (0 : ℝ) < (m : ℝ) ^ c := pow_pos hm_pos c
      rw [inv_le_iff_one_le_mul₀ hmc_pos]
      exact hqm_r
    exact le_of_pow_le_pow_left₀ (ne_of_gt hb_pos) hq_nn hpow_le
  have hP_le : (P : ℝ) ^ (-α) ≤ (R : ℝ) := hpow_bound P a R hP hR0 hRP
  -- Identify N.primeFactors and N.factorization via induction on facs
  have hprod_equiv : ∀ (L : List (ℕ × ℕ × ℚ)),
      (L.map Prod.fst).Nodup →
      (∀ x ∈ L, x.1.Prime ∧ 0 < x.2.1 ∧ 0 ≤ x.2.2 ∧ x.2.2 < 1 ∧
        (1 : ℚ) ≤ x.2.2 ^ b * (x.1 : ℚ) ^ (b - a)) →
      let M : ℕ := (L.map (fun x => x.1 ^ x.2.1)).prod
      (∏ p ∈ M.primeFactors,
          ∑ k ∈ Finset.range (M.factorization p + 1), ((p : ℝ) ^ (-(1 - α))) ^ k) ≤
        (((L.map (fun x => hybridFactor x.2.1 x.2.2)).prod : ℚ) : ℝ) := by
    intro L
    induction L with
    | nil =>
      intro _ _; simp
    | cons hd tl ih =>
      intro hnd hL
      rcases hd with ⟨p, e, qp⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      have hp_spec := hL (p, e, qp) List.mem_cons_self
      have htl_spec : ∀ x ∈ tl, x.1.Prime ∧ 0 < x.2.1 ∧ 0 ≤ x.2.2 ∧ x.2.2 < 1 ∧
          (1 : ℚ) ≤ x.2.2 ^ b * (x.1 : ℚ) ^ (b - a) :=
        fun x hx => hL x (List.mem_cons_of_mem _ hx)
      have hp_prime : p.Prime := hp_spec.1
      have he_pos : 0 < e := hp_spec.2.1
      let M_tl : ℕ := (tl.map (fun x => x.1 ^ x.2.1)).prod
      have hMtl_pos : 0 < M_tl := List.prod_pos fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact pow_pos (htl_spec x hx).1.pos _
      have hMtl_ne : M_tl ≠ 0 := ne_of_gt hMtl_pos
      have hp_not_dvd : ¬ p ∣ M_tl := by
        intro hdvd
        have hlist : ∀ (l : List ℕ), p ∣ l.prod → ∃ y ∈ l, p ∣ y := by
          intro l
          induction l with
          | nil => intro h; exact absurd (Nat.eq_one_of_dvd_one h) hp_prime.ne_one
          | cons a l ihl =>
            intro h; rw [List.prod_cons] at h
            rcases hp_prime.dvd_mul.mp h with ha | hl
            · exact ⟨a, List.mem_cons_self, ha⟩
            · rcases ihl hl with ⟨y, hy, hpy⟩; exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩
        rcases hlist _ hdvd with ⟨y, hy, hpy⟩
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hpx : p = x.1 := (Nat.prime_dvd_prime_iff_eq hp_prime (htl_spec x hx).1).mp
          (hp_prime.dvd_of_dvd_pow hpy)
        exact hnd.1 ⟨x, hx, hpx.symm⟩
      have hM_eq : (((p, e, qp) :: tl).map (fun x => x.1 ^ x.2.1)).prod = p ^ e * M_tl := rfl
      have hpf : (p ^ e * M_tl).primeFactors = insert p M_tl.primeFactors := by
        rw [Nat.primeFactors_mul (pow_ne_zero e hp_prime.ne_zero) hMtl_ne,
            Nat.primeFactors_pow p (ne_of_gt he_pos), hp_prime.primeFactors]
        simp
      have hp_not_mem : p ∉ M_tl.primeFactors := fun hmem =>
        hp_not_dvd (Nat.dvd_of_mem_primeFactors hmem)
      have hfac_p : (p ^ e * M_tl).factorization p = e := by
        rw [Nat.factorization_mul (pow_ne_zero e hp_prime.ne_zero) hMtl_ne]
        simp [Nat.factorization_pow, hp_prime.factorization, Nat.factorization_eq_zero_of_not_dvd hp_not_dvd]
      have hfac_other : ∀ q ∈ M_tl.primeFactors, (p ^ e * M_tl).factorization q = M_tl.factorization q := by
        intro q hq
        have hqp : q ≠ p := fun heq => hp_not_mem (heq ▸ hq)
        rw [Nat.factorization_mul (pow_ne_zero e hp_prime.ne_zero) hMtl_ne, Finsupp.add_apply]
        have hpeq : (p ^ e).factorization q = 0 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp_prime.factorization,
              Finsupp.single_eq_of_ne hqp, mul_zero]
        omega
      -- Head factor inequality: ∑_{k=0}^e (p^(-(1-α)))^k ≤ hybridFactor e qp
      have h1mα : -(1 - α) = -(((b - a : ℕ) : ℝ) / (b : ℝ)) := by
        have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
          exact_mod_cast Nat.cast_sub (le_of_lt hab)
        dsimp only [α]; rw [hba]; field_simp [ne_of_gt hb_real]
      have hqp_le : (p : ℝ) ^ (-(1 - α)) ≤ (qp : ℝ) := by
        rw [h1mα]
        exact hpow_bound p (b - a) qp hp_prime.one_le hp_spec.2.2.1 hp_spec.2.2.2.2
      have hhead_le :
          (∑ k ∈ Finset.range (e + 1), ((p : ℝ) ^ (-(1 - α))) ^ k) ≤ (hybridFactor e qp : ℝ) := by
        have hsum_le :
            (∑ k ∈ Finset.range (e + 1), ((p : ℝ) ^ (-(1 - α))) ^ k) ≤
            (∑ k ∈ Finset.range (e + 1), (qp : ℝ) ^ k) := by
          apply Finset.sum_le_sum; intro k _
          exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg p) _) hqp_le k
        refine le_trans hsum_le ?_
        match e with
        | 0 => simp [hybridFactor]
        | 1 => simp [hybridFactor, Finset.sum_range_succ]
        | 2 => simp [hybridFactor, Finset.sum_range_succ]
        | 3 => simp [hybridFactor, Finset.sum_range_succ]
        | e' + 4 =>
          have hqp_nn : (0 : ℝ) ≤ (qp : ℝ) := by exact_mod_cast hp_spec.2.2.1
          have hqp_lt1 : (qp : ℝ) < 1 := by exact_mod_cast hp_spec.2.2.2.1
          have h1m : 0 < 1 - (qp : ℝ) := by linarith
          have hgeom : (∑ k ∈ Finset.range (e' + 4 + 1), (qp : ℝ) ^ k) * (1 - (qp : ℝ)) =
              1 - (qp : ℝ) ^ (e' + 4 + 1) := by
            have h1 := geom_sum_mul_neg (qp : ℝ) (e' + 4 + 1); linarith
          have hle1 : (∑ k ∈ Finset.range (e' + 4 + 1), (qp : ℝ) ^ k) * (1 - (qp : ℝ)) ≤ 1 := by
            rw [hgeom]; linarith [pow_nonneg hqp_nn (e' + 4 + 1)]
          change (∑ k ∈ Finset.range (e' + 4 + 1), (qp : ℝ) ^ k) ≤ (((1 - qp)⁻¹ : ℚ) : ℝ)
          rw [Rat.cast_inv, Rat.cast_sub, Rat.cast_one, ← one_div, le_div_iff₀ h1m]
          exact hle1
      have hhead_nn : 0 ≤ ∑ k ∈ Finset.range (e + 1), ((p : ℝ) ^ (-(1 - α))) ^ k :=
        Finset.sum_nonneg fun k _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) k
      have htl_nn : 0 ≤ ∏ q ∈ M_tl.primeFactors,
          ∑ k ∈ Finset.range (M_tl.factorization q + 1), ((q : ℝ) ^ (-(1 - α))) ^ k :=
        Finset.prod_nonneg fun q _ => Finset.sum_nonneg fun k _ =>
          pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) k
      have hhyb_nn : (0 : ℝ) ≤ (hybridFactor e qp : ℝ) := le_trans hhead_nn hhead_le
      dsimp only
      rw [hM_eq, hpf, Finset.prod_insert hp_not_mem, hfac_p]
      have hcongr :
          ∏ q ∈ M_tl.primeFactors,
            ∑ k ∈ Finset.range ((p ^ e * M_tl).factorization q + 1), ((q : ℝ) ^ (-(1 - α))) ^ k =
          ∏ q ∈ M_tl.primeFactors,
            ∑ k ∈ Finset.range (M_tl.factorization q + 1), ((q : ℝ) ^ (-(1 - α))) ^ k :=
        Finset.prod_congr rfl fun q hq => by rw [hfac_other q hq]
      rw [hcongr]
      simp only [List.map_cons, List.prod_cons, Rat.cast_mul]
      exact mul_le_mul hhead_le (ih hnd.2 htl_spec) htl_nn hhyb_nn
  have hprod_le := hprod_equiv facs hnodup hfacs
  dsimp only at hprod_le
  rw [← hN_eq] at hprod_le
  have h1 := rankin_divisor_tail_finite hN_ne hP hα0
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR0
  have hprod_nn : 0 ≤ ∏ p ∈ N.primeFactors,
      ∑ k ∈ Finset.range (N.factorization p + 1), ((p : ℝ) ^ (-(1 - α))) ^ k :=
    Finset.prod_nonneg fun p _ => Finset.sum_nonneg fun k _ =>
      pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) k
  rw [Rat.cast_mul]
  exact le_trans h1 (mul_le_mul hP_le hprod_le hprod_nn hR_nn)

-- ==============================================================================
-- SECTION 3: EXACT DIVISOR-LIST CERTIFICATES (PSL(3,4), SPORADICS, ALL 32 PSL(2,q))
-- ==============================================================================

/-- Exact `phiSum M r` ratio bounds for `M ∈ {2, 3, 4, 5, 6, 8, 12}`. -/
def phiMaxRatio (M : ℕ) : ℕ × ℕ :=
  match M with
  | 2 => (3, 2)
  | 3 => (4, 3)
  | 4 => (7, 4)
  | 5 => (6, 5)
  | 6 => (2, 1)
  | 8 => (15, 8)
  | 12 => (8, 3)
  | _ => (M, 1)

private theorem phiSum_ratio_of_nat (M pn pd : ℕ)
    (h : ∀ r ∈ Finset.Icc 1 M, (∑ t ∈ M.divisors.filter (· ≤ r), t) * pd ≤ pn * r) :
    ∀ r ∈ Finset.Icc 1 M, phiSum M r * (pd : ℚ) ≤ (pn : ℚ) * (r : ℚ) := by
  intro r hr
  unfold phiSum
  rw [← Nat.cast_sum]
  exact_mod_cast h r hr

theorem phiSum_ratio_bound_2 : ∀ r ∈ Finset.Icc 1 2, phiSum 2 r * 2 ≤ 3 * (r : ℚ) :=
  phiSum_ratio_of_nat 2 3 2 (by decide)

theorem phiSum_ratio_bound_3 : ∀ r ∈ Finset.Icc 1 3, phiSum 3 r * 3 ≤ 4 * (r : ℚ) :=
  phiSum_ratio_of_nat 3 4 3 (by decide)

theorem phiSum_ratio_bound_4 : ∀ r ∈ Finset.Icc 1 4, phiSum 4 r * 4 ≤ 7 * (r : ℚ) :=
  phiSum_ratio_of_nat 4 7 4 (by decide)

theorem phiSum_ratio_bound_5 : ∀ r ∈ Finset.Icc 1 5, phiSum 5 r * 5 ≤ 6 * (r : ℚ) :=
  phiSum_ratio_of_nat 5 6 5 (by decide)

theorem phiSum_ratio_bound_6 : ∀ r ∈ Finset.Icc 1 6, phiSum 6 r * 1 ≤ 2 * (r : ℚ) :=
  phiSum_ratio_of_nat 6 2 1 (by decide)

theorem phiSum_ratio_bound_8 : ∀ r ∈ Finset.Icc 1 8, phiSum 8 r * 8 ≤ 15 * (r : ℚ) :=
  phiSum_ratio_of_nat 8 15 8 (by decide)

theorem phiSum_ratio_bound_12 : ∀ r ∈ Finset.Icc 1 12, phiSum 12 r * 3 ≤ 8 * (r : ℚ) :=
  phiSum_ratio_of_nat 12 8 3 (by decide)

/-- Depth-`O(ω(N))` tail divisor sum `∑_{d | N, d ≥ P} N / d` without allocating divisor lists. -/
def sumTailFac (N P : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], d => if P ≤ d then N / d else 0
  | (p, e) :: rest, d =>
    (List.range (e + 1)).foldl (fun acc k => acc + sumTailFac N P rest (d * p ^ k)) 0

private theorem foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f a)]; omega

private theorem nat_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private theorem nat_sum_biUnion_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (nat_sum_union_le (t a) (s.biUnion t) f) (Nat.add_le_add_left ih _)

theorem sum_divisors_filter_le_sumTailFac (N P : ℕ) (facs : List (ℕ × ℕ))
    (hprimes : ∀ x ∈ facs, x.1.Prime) :
    ∀ d₁ : ℕ,
      (∑ d ∈ ((facs.map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod).divisors.filter (fun d => P ≤ d₁ * d),
        N / (d₁ * d)) ≤ sumTailFac N P facs d₁ := by
  induction facs with
  | nil =>
    intro d₁
    simp only [List.map_nil, List.prod_nil, Nat.divisors_one, sumTailFac]
    by_cases h : P ≤ d₁ <;> simp [h, Finset.filter_singleton]
  | cons hd tl ih =>
    rcases hd with ⟨p, e⟩
    intro d₁
    have hp : p.Prime := hprimes (p, e) List.mem_cons_self
    have htl : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    set M : ℕ := (tl.map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod
    have hM_pos : 0 < M := List.prod_pos fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact pow_pos (htl x hx).pos _
    have hsub :
        (p ^ e * M).divisors.filter (fun d => P ≤ d₁ * d) ⊆
        (Finset.range (e + 1)).biUnion (fun k =>
          (M.divisors.filter (fun m => P ≤ (d₁ * p ^ k) * m)).image (p ^ k * ·)) := by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨a, m, ha, hm, rfl⟩ := Nat.dvd_mul.mp hd.1.1
      rcases (Nat.dvd_prime_pow hp).mp ha with ⟨k, hke, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hke),
        Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm, ne_of_gt hM_pos⟩,
          by simpa [mul_assoc] using hd.2⟩, rfl⟩⟩
    calc
      ∑ d ∈ (p ^ e * M).divisors.filter (fun d => P ≤ d₁ * d), N / (d₁ * d)
          ≤ ∑ d ∈ (Finset.range (e + 1)).biUnion (fun k =>
              (M.divisors.filter (fun m => P ≤ (d₁ * p ^ k) * m)).image (p ^ k * ·)), N / (d₁ * d) :=
            Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ k ∈ Finset.range (e + 1),
            ∑ d ∈ (M.divisors.filter (fun m => P ≤ (d₁ * p ^ k) * m)).image (p ^ k * ·), N / (d₁ * d) :=
            nat_sum_biUnion_le _ _ _
      _ ≤ ∑ k ∈ Finset.range (e + 1),
            ∑ m ∈ M.divisors.filter (fun m => P ≤ (d₁ * p ^ k) * m), N / ((d₁ * p ^ k) * m) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Finset.sum_image (fun m₁ _ m₂ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) h)]
            refine Finset.sum_le_sum fun m _ => by rw [mul_assoc]
      _ ≤ ∑ k ∈ Finset.range (e + 1), sumTailFac N P tl (d₁ * p ^ k) :=
            Finset.sum_le_sum fun k _ => ih htl (d₁ * p ^ k)
      _ = sumTailFac N P ((p, e) :: tl) d₁ := by
            simp only [sumTailFac, foldl_add_eq_sum, zero_add]
            have hrange : ∀ n (g : ℕ → ℕ), ∑ k ∈ Finset.range n, g k = ((List.range n).map g).sum := by
              intro n g
              induction n with
              | zero => simp
              | succ n ihn =>
                rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
                    List.map_singleton, List.sum_singleton, ihn]
            exact hrange (e + 1) _

/-- Master exact divisor-tail certificate theorem using depth-`O(ω(N))` `sumTailFac`. -/
theorem exact_div_tail_cert {N M P phiNum phiDen : ℕ}
    {facs : List (ℕ × ℕ)} {small : List ℕ}
    (hN : 0 < N) (hDen : 0 < phiDen)
    (hfac_eq : N = (facs.map (fun x => x.1 ^ x.2)).prod)
    (hprimes : ∀ x ∈ facs, x.1.Prime)
    (hsmall_dvd : ∀ d ∈ small, d ∣ N)
    (hphi : ∀ r ∈ Finset.Icc 1 M, phiSum M r * (phiDen : ℚ) ≤ (phiNum : ℚ) * (r : ℚ))
    (hcheck : ((small.map (N / ·)).sum + sumTailFac N P facs 1) * phiNum < N * phiDen) :
    ∀ r ∈ Finset.Icc 1 M,
      (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum M r < (r : ℚ) := by
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hDen_pos : (0 : ℚ) < (phiDen : ℚ) := by exact_mod_cast hDen
  have hdvd_union : ∀ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), d ∣ N := by
    intro d hd
    rcases Finset.mem_union.mp hd with hs | ht
    · exact hsmall_dvd d (List.mem_toFinset.mp hs)
    · exact (Nat.mem_divisors.mp (Finset.mem_filter.mp ht).1).1
  have hN_mul_eq :
      (N : ℚ) * (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) =
      ((∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), N / d : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdk : d ∣ N := hdvd_union d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk hN
    have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
    have hmulq : ((N / d : ℕ) : ℚ) * (d : ℚ) = (N : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdk
    rw [mul_one_div, div_eq_iff hd_ne]; exact hmulq.symm
  have hsum_nat_le :
      (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), N / d) ≤
        (small.map (N / ·)).sum + sumTailFac N P facs 1 := by
    have h1 : (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), N / d) ≤
        (∑ d ∈ small.toFinset, N / d) + (∑ d ∈ N.divisors.filter (P ≤ ·), N / d) :=
      nat_sum_union_le _ _ _
    have h2 : (∑ d ∈ small.toFinset, N / d) ≤ (small.map (N / ·)).sum := by
      have hsubm : small.toFinset.val ≤ (small : Multiset ℕ) := by
        simpa using (List.dedup_sublist small).subperm
      rcases Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := (N / ·)) hsubm) with ⟨rest, hrest⟩
      have hLsum : ((small : Multiset ℕ).map (N / ·)).sum = (small.map (N / ·)).sum := by simp
      rw [Finset.sum_eq_multiset_sum, ← hLsum, hrest, Multiset.sum_add]
      exact Nat.le_add_right _ _
    have h3 : (∑ d ∈ N.divisors.filter (P ≤ ·), N / d) ≤ sumTailFac N P facs 1 := by
      have h := sum_divisors_filter_le_sumTailFac N P facs hprimes 1
      simpa [← hfac_eq] using h
    omega
  have hstrict :
      (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) * (phiNum : ℚ) <
        (phiDen : ℚ) := by
    have h1 : (N : ℚ) * ((∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) *
        (phiNum : ℚ)) < (N : ℚ) * (phiDen : ℚ) := by
      rw [← mul_assoc, hN_mul_eq]
      have h2 : ((∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), N / d : ℕ) : ℚ) * (phiNum : ℚ) ≤
          (((small.map (N / ·)).sum + sumTailFac N P facs 1 : ℕ) : ℚ) * (phiNum : ℚ) := by
        exact_mod_cast Nat.mul_le_mul_right phiNum hsum_nat_le
      have h3 : (((small.map (N / ·)).sum + sumTailFac N P facs 1 : ℕ) : ℚ) * (phiNum : ℚ) <
          (N : ℚ) * (phiDen : ℚ) := by exact_mod_cast hcheck
      linarith
    exact lt_of_mul_lt_mul_left h1 (le_of_lt hNpos)
  intro r hr
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
  have hS_nn : (0 : ℚ) ≤ ∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hmul_den :
      ((∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum M r) *
        (phiDen : ℚ) < (r : ℚ) * (phiDen : ℚ) := by
    calc
      ((∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum M r) *
          (phiDen : ℚ)
          = (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) *
              (phiSum M r * (phiDen : ℚ)) := by ring
      _ ≤ (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) *
            ((phiNum : ℚ) * (r : ℚ)) := mul_le_mul_of_nonneg_left (hphi r hr) hS_nn
      _ = ((∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) * (phiNum : ℚ)) *
            (r : ℚ) := by ring
      _ < (phiDen : ℚ) * (r : ℚ) := mul_lt_mul_of_pos_right hstrict hr_pos
      _ = (r : ℚ) * (phiDen : ℚ) := mul_comm _ _
  exact lt_of_mul_lt_mul_right hmul_den (le_of_lt hDen_pos)

/-- Exact `PSL(3, 4)` certificate (`|PSL(3, 4)| = 20160`, `|Out| = 12`, `Σ · Φ(12) ≤ 311/840 < 1`). -/
theorem cert_PSL34 :
    ∀ r ∈ Finset.Icc 1 12,
      (∑ d ∈ ([21, 56, 105, 120, 126, 210, 252, 280, 315] : List ℕ).toFinset ∪
        (20160 : ℕ).divisors.filter (336 ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum 12 r < (r : ℚ) :=
  exact_div_tail_cert (N := 20160) (M := 12) (P := 336) (phiNum := 8) (phiDen := 3)
    (facs := [(2, 6), (3, 2), (5, 1), (7, 1)])
    (small := [21, 56, 105, 120, 126, 210, 252, 280, 315])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_12 (by decide)

/-- Exact `M₁₂` certificate (`|M₁₂| = 95040`, `|Out| = 2`, `Σ · 3/2 ≤ 22247/63360 < 1`). -/
theorem cert_M12 :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ ([12, 66] : List ℕ).toFinset ∪ (95040 : ℕ).divisors.filter (132 ≤ ·),
        (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) :=
  exact_div_tail_cert (N := 95040) (M := 2) (P := 132) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 6), (3, 3), (5, 1), (11, 1)]) (small := [12, 66])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact `M₂₂` certificate (`|M₂₂| = 443520`, `|Out| = 2`, `Σ · 3/2 ≤ 2899/14784 < 1`). -/
theorem cert_M22 :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ ([22, 77, 176, 231, 330] : List ℕ).toFinset ∪ (443520 : ℕ).divisors.filter (462 ≤ ·),
        (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) :=
  exact_div_tail_cert (N := 443520) (M := 2) (P := 462) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 7), (3, 2), (5, 1), (7, 1), (11, 1)]) (small := [22, 77, 176, 231, 330])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact `J₂` certificate (`|J₂| = 604800`, `P = 100`, `|Out| = 2`, `25933/67200 < 1`). -/
theorem cert_J2 :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (604800 : ℕ).divisors.filter (100 ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) := by
  simpa using exact_div_tail_cert (N := 604800) (M := 2) (P := 100) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 7), (3, 3), (5, 2), (7, 1)]) (small := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact Tits group `²F₄(2)'` certificate (`|²F₄(2)'| = 17971200`, `P = 1600`, `|Out| = 2`). -/
theorem cert_Tits :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (17971200 : ℕ).divisors.filter (1600 ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) := by
  simpa using exact_div_tail_cert (N := 17971200) (M := 2) (P := 1600) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 11), (3, 3), (5, 2), (13, 1)]) (small := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact `J₃` certificate (`|J₃| = 50232960`, `P = 6156`, `|Out| = 2`). -/
theorem cert_J3 :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (50232960 : ℕ).divisors.filter (6156 ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) := by
  simpa using exact_div_tail_cert (N := 50232960) (M := 2) (P := 6156) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 7), (3, 5), (5, 1), (17, 1), (19, 1)]) (small := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact `HS` certificate (`|HS| = 44352000`, `P = 100`, `|Out| = 2`). -/
theorem cert_HS :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (44352000 : ℕ).divisors.filter (100 ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) := by
  simpa using exact_div_tail_cert (N := 44352000) (M := 2) (P := 100) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 9), (3, 2), (5, 3), (7, 1), (11, 1)]) (small := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact `McL` certificate (`|McL| = 898128000`, `P = 275`, `|Out| = 2`). -/
theorem cert_McL :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (898128000 : ℕ).divisors.filter (275 ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) := by
  simpa using exact_div_tail_cert (N := 898128000) (M := 2) (P := 275) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 7), (3, 6), (5, 3), (7, 1), (11, 1)]) (small := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact certificate table for ALL 32 prime powers `q ∈ [7, 105] \ {9}` (`PSL(2, q)`):
each entry is `(q, p, f, N, M, P, phiNum, phiDen, facs)`. -/
def psl2SmallTable : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) :=
  [ (7,   7, 1, 168,    2, 7,   3,  2, [(2, 3), (3, 1), (7, 1)]),
    (8,   2, 3, 504,    3, 9,   4,  3, [(2, 3), (3, 2), (7, 1)]),
    (11, 11, 1, 660,    2, 11,  3,  2, [(2, 2), (3, 1), (5, 1), (11, 1)]),
    (13, 13, 1, 1092,   2, 14,  3,  2, [(2, 2), (3, 1), (7, 1), (13, 1)]),
    (16,  2, 4, 4080,   4, 17,  7,  4, [(2, 4), (3, 1), (5, 1), (17, 1)]),
    (17, 17, 1, 2448,   2, 18,  3,  2, [(2, 4), (3, 2), (17, 1)]),
    (19, 19, 1, 3420,   2, 20,  3,  2, [(2, 2), (3, 2), (5, 1), (19, 1)]),
    (23, 23, 1, 6072,   2, 24,  3,  2, [(2, 3), (3, 1), (11, 1), (23, 1)]),
    (25,  5, 2, 7800,   4, 26,  7,  4, [(2, 3), (3, 1), (5, 2), (13, 1)]),
    (27,  3, 3, 9828,   6, 28,  2,  1, [(2, 2), (3, 3), (7, 1), (13, 1)]),
    (29, 29, 1, 12180,  2, 30,  3,  2, [(2, 2), (3, 1), (5, 1), (7, 1), (29, 1)]),
    (31, 31, 1, 14880,  2, 32,  3,  2, [(2, 5), (3, 1), (5, 1), (31, 1)]),
    (32,  2, 5, 32736,  5, 33,  6,  5, [(2, 5), (3, 1), (11, 1), (31, 1)]),
    (37, 37, 1, 25308,  2, 38,  3,  2, [(2, 2), (3, 2), (19, 1), (37, 1)]),
    (41, 41, 1, 34440,  2, 42,  3,  2, [(2, 3), (3, 1), (5, 1), (7, 1), (41, 1)]),
    (43, 43, 1, 39732,  2, 44,  3,  2, [(2, 2), (3, 1), (7, 1), (11, 1), (43, 1)]),
    (47, 47, 1, 51888,  2, 48,  3,  2, [(2, 4), (3, 1), (23, 1), (47, 1)]),
    (49,  7, 2, 58800,  4, 50,  7,  4, [(2, 4), (3, 1), (5, 2), (7, 2)]),
    (53, 53, 1, 74412,  2, 54,  3,  2, [(2, 2), (3, 3), (13, 1), (53, 1)]),
    (59, 59, 1, 102660, 2, 60,  3,  2, [(2, 2), (3, 1), (5, 1), (29, 1), (59, 1)]),
    (61, 61, 1, 113460, 2, 62,  3,  2, [(2, 2), (3, 1), (5, 1), (31, 1), (61, 1)]),
    (64,  2, 6, 262080, 6, 65,  2,  1, [(2, 6), (3, 2), (5, 1), (7, 1), (13, 1)]),
    (67, 67, 1, 150348, 2, 68,  3,  2, [(2, 2), (3, 1), (11, 1), (17, 1), (67, 1)]),
    (71, 71, 1, 178920, 2, 72,  3,  2, [(2, 3), (3, 2), (5, 1), (7, 1), (71, 1)]),
    (73, 73, 1, 194472, 2, 74,  3,  2, [(2, 3), (3, 2), (37, 1), (73, 1)]),
    (79, 79, 1, 246480, 2, 80,  3,  2, [(2, 4), (3, 1), (5, 1), (13, 1), (79, 1)]),
    (81,  3, 4, 265680, 8, 82, 15,  8, [(2, 4), (3, 4), (5, 1), (41, 1)]),
    (83, 83, 1, 285852, 2, 84,  3,  2, [(2, 2), (3, 1), (7, 1), (41, 1), (83, 1)]),
    (89, 89, 1, 352440, 2, 90,  3,  2, [(2, 3), (3, 2), (5, 1), (11, 1), (89, 1)]),
    (97, 97, 1, 456288, 2, 98,  3,  2, [(2, 5), (3, 1), (7, 2), (97, 1)]),
    (101, 101, 1, 515100, 2, 102, 3, 2, [(2, 2), (3, 1), (5, 2), (17, 1), (101, 1)]),
    (103, 103, 1, 546312, 2, 104, 3, 2, [(2, 3), (3, 1), (13, 1), (17, 1), (103, 1)]) ]

/-- Order of `PSL(2, q)`: `q * (q^2 - 1) / gcd(2, q - 1)`. -/
def psl2Order (q : ℕ) : ℕ := q * (q * q - 1) / Nat.gcd 2 (q - 1)

/-- Minimal faithful permutation degree `P(PSL(2, q))` for `q ≥ 7, q ≠ 9`. -/
def psl2MinDeg (q : ℕ) : ℕ := if q = 7 then 7 else if q = 11 then 11 else q + 1

/-- Outer automorphism order `|Out(PSL(2, p^f))| = gcd(2, p^f - 1) * f`. -/
def psl2OutOrder (p f : ℕ) : ℕ := Nat.gcd 2 (p ^ f - 1) * f

/-- **Complete Exact Rational Certificate for ALL 32 prime powers `7 ≤ q ≤ 105, q ≠ 9`:**
For every prime `p` and `f ≥ 1` with `q = p^f ∈ [7, 105] \ {9}`,
`(∑ d ∈ (psl2Order q).divisors.filter (psl2MinDeg q ≤ ·), 1/d) * phiSum (psl2OutOrder p f) r < r`
for all `r ∈ [1, psl2OutOrder p f]`. -/
theorem cert_PSL2_all_small (p f : ℕ) (hp : p.Prime) (hf : 0 < f)
    (hq7 : 7 ≤ p ^ f) (hq105 : p ^ f ≤ 105) (hq9 : p ^ f ≠ 9) :
    ∀ r ∈ Finset.Icc 1 (psl2OutOrder p f),
      (∑ d ∈ (psl2Order (p ^ f)).divisors.filter (psl2MinDeg (p ^ f) ≤ ·), (1 : ℚ) / (d : ℚ)) *
        phiSum (psl2OutOrder p f) r < (r : ℚ) := by
  have hp_le : p ≤ 105 := le_trans (Nat.le_self_pow (ne_of_gt hf) p) hq105
  have hf_le : f ≤ 6 := by
    by_contra hgt; push_neg at hgt
    have h2 : 2 ^ 7 ≤ p ^ f := le_trans (Nat.pow_le_pow_right (by decide) hgt) (Nat.pow_le_pow_left hp.two_le f)
    omega
  -- Check that (p, f) appears in psl2SmallTable (small chunks to stay well under default maxRecDepth)
  have hmem_table :
      ∃ entry ∈ psl2SmallTable, entry.1 = p ^ f ∧ entry.2.1 = p ∧ entry.2.2.1 = f := by
    have hcheck_f1_1 : ∀ p' ∈ List.range' 7 25, p'.Prime →
        psl2SmallTable.any (fun e => e.1 == p' && e.2.1 == p' && e.2.2.1 == 1) = true := by decide
    have hcheck_f1_2 : ∀ p' ∈ List.range' 32 25, p'.Prime →
        psl2SmallTable.any (fun e => e.1 == p' && e.2.1 == p' && e.2.2.1 == 1) = true := by decide
    have hcheck_f1_3 : ∀ p' ∈ List.range' 57 25, p'.Prime →
        psl2SmallTable.any (fun e => e.1 == p' && e.2.1 == p' && e.2.2.1 == 1) = true := by decide
    have hcheck_f1_4 : ∀ p' ∈ List.range' 82 24, p'.Prime →
        psl2SmallTable.any (fun e => e.1 == p' && e.2.1 == p' && e.2.2.1 == 1) = true := by decide
    have hcheck_fge2 : ∀ p' ∈ ([2, 3, 5, 7] : List ℕ), ∀ f' ∈ ([2, 3, 4, 5, 6] : List ℕ),
        7 ≤ p' ^ f' → p' ^ f' ≤ 105 → p' ^ f' ≠ 9 →
        psl2SmallTable.any (fun e => e.1 == p' ^ f' && e.2.1 == p' && e.2.2.1 == f') = true := by decide
    have h1 : psl2SmallTable.any (fun e => e.1 == p ^ f && e.2.1 == p && e.2.2.1 == f) = true := by
      by_cases hf1 : f = 1
      · subst hf1; simp only [pow_one] at hq7 hq105 ⊢
        by_cases h32 : p < 32
        · exact hcheck_f1_1 p (List.mem_range'.mpr ⟨p - 7, by omega, by omega⟩) hp
        · by_cases h57 : p < 57
          · exact hcheck_f1_2 p (List.mem_range'.mpr ⟨p - 32, by omega, by omega⟩) hp
          · by_cases h82 : p < 82
            · exact hcheck_f1_3 p (List.mem_range'.mpr ⟨p - 57, by omega, by omega⟩) hp
            · exact hcheck_f1_4 p (List.mem_range'.mpr ⟨p - 82, by omega, by omega⟩) hp
      · have hf2 : 2 ≤ f := by omega
        have hp10 : p ≤ 10 := by
          by_contra hgt; push_neg at hgt
          have h121 : 11 ^ 2 ≤ p ^ f :=
            le_trans (Nat.pow_le_pow_right (by decide) hf2) (Nat.pow_le_pow_left hgt f)
          omega
        have hp_mem : p ∈ ([2, 3, 5, 7] : List ℕ) := by
          have : p ≥ 2 := hp.two_le
          interval_cases p <;> first | decide | exact absurd hp (by decide)
        have hf_mem : f ∈ ([2, 3, 4, 5, 6] : List ℕ) := by interval_cases f <;> decide
        exact hcheck_fge2 p hp_mem f hf_mem hq7 hq105 hq9
    rcases List.any_eq_true.mp h1 with ⟨entry, hentry, hpred⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    exact ⟨entry, hentry, hpred.1.1, hpred.1.2, hpred.2⟩
  obtain ⟨⟨q, p', f', N, M, P, pn, pd, facs⟩, hentry, hq_eq, hp_eq, hf_eq⟩ := hmem_table
  dsimp only at hq_eq hp_eq hf_eq
  subst hp_eq; subst hf_eq
  -- Verify all 32 table entries satisfy the exact_div_tail_cert invariants (split into 4 chunks of 8)
  let entryOK (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) : Prop :=
    let q := e.1; let p := e.2.1; let f := e.2.2.1
    let N := e.2.2.2.1; let M := e.2.2.2.2.1; let P := e.2.2.2.2.2.1
    let pn := e.2.2.2.2.2.2.1; let pd := e.2.2.2.2.2.2.2.1
    let facs := e.2.2.2.2.2.2.2.2
    0 < N ∧ 0 < pd ∧
    N = psl2Order q ∧ P = psl2MinDeg q ∧ M = psl2OutOrder p f ∧
    N = (facs.map (fun x => x.1 ^ x.2)).prod ∧
    (∀ x ∈ facs, x.1.Prime) ∧
    ((M = 2 ∧ pn = 3 ∧ pd = 2) ∨ (M = 3 ∧ pn = 4 ∧ pd = 3) ∨
     (M = 4 ∧ pn = 7 ∧ pd = 4) ∨ (M = 5 ∧ pn = 6 ∧ pd = 5) ∨
     (M = 6 ∧ pn = 2 ∧ pd = 1) ∨ (M = 8 ∧ pn = 15 ∧ pd = 8)) ∧
    ((([] : List ℕ).map (N / ·)).sum + sumTailFac N P facs 1) * pn < N * pd
  have hall_1 : ∀ e ∈ psl2SmallTable.take 8, entryOK e := by decide
  have hall_2 : ∀ e ∈ (psl2SmallTable.drop 8).take 8, entryOK e := by decide
  have hall_3 : ∀ e ∈ (psl2SmallTable.drop 16).take 8, entryOK e := by decide
  have hall_4 : ∀ e ∈ psl2SmallTable.drop 24, entryOK e := by decide
  have hall_ok : ∀ e ∈ psl2SmallTable, entryOK e := by
    intro e he
    have hsplit : psl2SmallTable = psl2SmallTable.take 8 ++ (psl2SmallTable.drop 8).take 8 ++
        (psl2SmallTable.drop 16).take 8 ++ psl2SmallTable.drop 24 := by rfl
    rw [hsplit] at he
    simp only [List.mem_append] at he
    rcases he with ((h | h) | h) | h
    · exact hall_1 e h
    · exact hall_2 e h
    · exact hall_3 e h
    · exact hall_4 e h
  have hok := hall_ok _ hentry
  dsimp only [entryOK] at hok
  rcases hok with ⟨hN_pos, hpd_pos, hN_ord, hP_deg, hM_out, hfac_eq, hprimes, hphi_case, hcheck⟩
  have hphi : ∀ r ∈ Finset.Icc 1 M, phiSum M r * (pd : ℚ) ≤ (pn : ℚ) * (r : ℚ) := by
    rcases hphi_case with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact phiSum_ratio_bound_2
    · exact phiSum_ratio_bound_3
    · exact phiSum_ratio_bound_4
    · exact phiSum_ratio_bound_5
    · exact phiSum_ratio_bound_6
    · exact phiSum_ratio_bound_8
  have hcert := exact_div_tail_cert (N := N) (M := M) (P := P) (phiNum := pn) (phiDen := pd)
    (facs := facs) (small := []) hN_pos hpd_pos hfac_eq hprimes (by simp) hphi hcheck
  rw [← hq_eq, ← hN_ord, ← hP_deg, ← hM_out]
  simpa using hcert

-- ==============================================================================
-- SECTION 4: EXACT RATIONAL RANKIN CERTIFICATES (6 HUGE SPORADICS + PSL(11..14,2))
-- ==============================================================================

/-- Helper converting a real tail bound `∑_{d ≥ P} 1/d ≤ B` (with `(extra + B) * 3/2 < 1`)
into the `M = 2` Coset-Fiber inequality for all `r ∈ [1, 2]`. -/
private theorem rankin_to_coset_fiber_M2 {N P : ℕ} {extra B : ℚ}
    (hextra : 0 ≤ extra)
    (htail : (∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ)) ≤ (B : ℝ))
    (hB_lt : (extra + B) * (3 / 2 : ℚ) < 1) :
    ∀ r ∈ Finset.Icc 1 2,
      ((extra : ℝ) + (∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ))) * (phiSum 2 r : ℝ) < (r : ℝ) := by
  intro r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
  have hphi_nn : (0 : ℝ) ≤ (phiSum 2 r : ℝ) := by
    exact_mod_cast Finset.sum_nonneg (s := (2 : ℕ).divisors.filter (· ≤ r)) fun t _ => Nat.cast_nonneg (α := ℚ) t
  have hphi_le : (phiSum 2 r : ℝ) ≤ (3 / 2 : ℝ) * (r : ℝ) := by
    have hq := phiSum_ratio_bound_2 r hr
    have hr' : (phiSum 2 r : ℝ) * 2 ≤ 3 * (r : ℝ) := by exact_mod_cast hq
    linarith
  have htail_nn : (0 : ℝ) ≤ ∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hextra_r : (0 : ℝ) ≤ (extra : ℝ) := by exact_mod_cast hextra
  have hsum_nn : (0 : ℝ) ≤ (extra : ℝ) + (B : ℝ) := by linarith
  have hB_r : ((extra : ℝ) + (B : ℝ)) * (3 / 2 : ℝ) < 1 := by
    have h1 : (((extra + B) * (3 / 2 : ℚ) : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by exact_mod_cast hB_lt
    push_cast at h1; exact h1
  calc
    ((extra : ℝ) + (∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ))) * (phiSum 2 r : ℝ)
        ≤ ((extra : ℝ) + (B : ℝ)) * (phiSum 2 r : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hphi_nn
    _ ≤ ((extra : ℝ) + (B : ℝ)) * ((3 / 2 : ℝ) * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hphi_le hsum_nn
    _ = (((extra : ℝ) + (B : ℝ)) * (3 / 2 : ℝ)) * (r : ℝ) := by ring
    _ < 1 * (r : ℝ) := mul_lt_mul_of_pos_right hB_r hr_pos
    _ = (r : ℝ) := one_mul _

/-- Exact `He` certificate (`|He| = 4030387200`, `P = 2058`, `|Out| = 2`, hybrid Rankin `≤ 0.772 < 1`). -/
theorem cert_He :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (4030387200 : ℕ).divisors.filter (2058 ≤ ·), (1 : ℝ) / (d : ℝ)) * (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 1) (b := 2) (N := 4030387200) (P := 2058)
    (R := 221 / 10000)
    (facs := [(2, 10, (177/250 : ℚ)), (3, 3, (289/500 : ℚ)), (5, 2, (56/125 : ℚ)),
              (7, 3, (189/500 : ℚ)), (17, 1, (243/1000 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num)
  simpa using rankin_to_coset_fiber_M2 (extra := 0) (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact `Suz` certificate (`|Suz| = 448345497600`, `P = 1782`, `|Out| = 2`, hybrid Rankin `≤ 0.977 < 1`). -/
theorem cert_Suz :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (448345497600 : ℕ).divisors.filter (1782 ≤ ·), (1 : ℝ) / (d : ℝ)) * (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 3) (b := 5) (N := 448345497600) (P := 1782)
    (R := 113 / 10000)
    (facs := [(2, 13, (379/500 : ℚ)), (3, 7, (129/200 : ℚ)), (5, 2, (263/500 : ℚ)),
              (7, 1, (23/50 : ℚ)), (11, 1, (48/125 : ℚ)), (13, 1, (359/1000 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num)
  simpa using rankin_to_coset_fiber_M2 (extra := 0) (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact `O'N` certificate (`|O'N| = 460815505920`, `P = 122760`, `|Out| = 2`, hybrid Rankin `≤ 0.153 < 1`). -/
theorem cert_ON :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (460815505920 : ℕ).divisors.filter (122760 ≤ ·), (1 : ℝ) / (d : ℝ)) * (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 1) (b := 2) (N := 460815505920) (P := 122760)
    (R := 29 / 10000)
    (facs := [(2, 9, (177/250 : ℚ)), (3, 4, (289/500 : ℚ)), (5, 1, (56/125 : ℚ)),
              (7, 3, (189/500 : ℚ)), (11, 1, (151/500 : ℚ)), (19, 1, (23/100 : ℚ)),
              (31, 1, (9/50 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num)
  simpa using rankin_to_coset_fiber_M2 (extra := 0) (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact `Fi₂₂` certificate (`|Fi₂₂| = 64561751654400`, `P = 3510`, `|Out| = 2`, hybrid Rankin `≤ 0.778 < 1`). -/
theorem cert_Fi22 :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (64561751654400 : ℕ).divisors.filter (3510 ≤ ·), (1 : ℝ) / (d : ℝ)) * (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 1) (b := 2) (N := 64561751654400) (P := 3510)
    (R := 169 / 10000)
    (facs := [(2, 17, (177/250 : ℚ)), (3, 9, (289/500 : ℚ)), (5, 2, (56/125 : ℚ)),
              (7, 1, (189/500 : ℚ)), (11, 1, (151/500 : ℚ)), (13, 1, (139/500 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num)
  simpa using rankin_to_coset_fiber_M2 (extra := 0) (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact `HN` certificate (`|HN| = 273030912000000`, `P = 1140000`, `|Out| = 2`, hybrid Rankin `≤ 0.049 < 1`). -/
theorem cert_HN :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (273030912000000 : ℕ).divisors.filter (1140000 ≤ ·), (1 : ℝ) / (d : ℝ)) * (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 1) (b := 2) (N := 273030912000000) (P := 1140000)
    (R := 1 / 1000)
    (facs := [(2, 14, (177/250 : ℚ)), (3, 6, (289/500 : ℚ)), (5, 6, (56/125 : ℚ)),
              (7, 1, (189/500 : ℚ)), (11, 1, (151/500 : ℚ)), (19, 1, (23/100 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num)
  simpa using rankin_to_coset_fiber_M2 (extra := 0) (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact `Fi₂₄'` certificate (`|Fi₂₄'| = 1255205709190661721292800`, `P = 306936`, `|Out| = 2`, hybrid Rankin `≤ 0.179 < 1`). -/
theorem cert_Fi24p :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (1255205709190661721292800 : ℕ).divisors.filter (306936 ≤ ·), (1 : ℝ) / (d : ℝ)) *
        (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 1) (b := 2)
    (N := 1255205709190661721292800) (P := 306936) (R := 19 / 10000)
    (facs := [(2, 21, (177/250 : ℚ)), (3, 16, (289/500 : ℚ)), (5, 2, (56/125 : ℚ)),
              (7, 3, (189/500 : ℚ)), (11, 1, (151/500 : ℚ)), (13, 1, (139/500 : ℚ)),
              (17, 1, (243/1000 : ℚ)), (23, 1, (209/1000 : ℚ)), (29, 1, (93/500 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num)
  simpa using rankin_to_coset_fiber_M2 (extra := 0) (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Order of `PSL(n, 2) = GL(n, 2)`: `2^(n(n-1)/2) * ∏_{k=2}^n (2^k - 1)`. -/
def psl2nOrder (n : ℕ) : ℕ :=
  2 ^ (n * (n - 1) / 2) * ((List.range' 2 (n - 1)).map (fun k => 2 ^ k - 1)).prod

/-- Exact Second-Index Jump certificate for `PSL(11, 2)` (`P₁ = 2047`, `P₂ = 698027`, `|Out| = 2`). -/
theorem cert_PSL_11_2 :
    ∀ r ∈ Finset.Icc 1 2,
      ((1 : ℝ) / 2047 +
        ∑ d ∈ (psl2nOrder 11).divisors.filter (698027 ≤ ·), (1 : ℝ) / (d : ℝ)) *
        (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 2) (b := 3)
    (N := psl2nOrder 11) (P := 698027) (R := 1 / 5000)
    (facs := [(2, 55, (397/500 : ℚ)), (3, 6, (347/500 : ℚ)), (5, 2, (117/200 : ℚ)),
              (7, 3, (523/1000 : ℚ)), (11, 1, (9/20 : ℚ)), (17, 1, (389/1000 : ℚ)),
              (23, 1, (44/125 : ℚ)), (31, 2, (319/1000 : ℚ)), (73, 1, (6/25 : ℚ)),
              (89, 1, (28/125 : ℚ)), (127, 1, (199/1000 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by unfold psl2nOrder; decide)
  simpa using rankin_to_coset_fiber_M2 (extra := 1 / 2047) (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact Second-Index Jump certificate for `PSL(12, 2)` (`P₁ = 4095`, `P₂ = 2794155`, `|Out| = 2`). -/
theorem cert_PSL_12_2 :
    ∀ r ∈ Finset.Icc 1 2,
      ((1 : ℝ) / 4095 +
        ∑ d ∈ (psl2nOrder 12).divisors.filter (2794155 ≤ ·), (1 : ℝ) / (d : ℝ)) *
        (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 2) (b := 3)
    (N := psl2nOrder 12) (P := 2794155) (R := 1 / 10000)
    (facs := [(2, 66, (397/500 : ℚ)), (3, 8, (347/500 : ℚ)), (5, 3, (117/200 : ℚ)),
              (7, 4, (523/1000 : ℚ)), (11, 1, (9/20 : ℚ)), (13, 1, (213/500 : ℚ)),
              (17, 1, (389/1000 : ℚ)), (23, 1, (44/125 : ℚ)), (31, 2, (319/1000 : ℚ)),
              (73, 1, (6/25 : ℚ)), (89, 1, (28/125 : ℚ)), (127, 1, (199/1000 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by unfold psl2nOrder; decide)
  simpa using rankin_to_coset_fiber_M2 (extra := 1 / 4095) (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact Second-Index Jump certificate for `PSL(13, 2)` (`P₁ = 8191`, `P₂ = 11180715`, `|Out| = 2`). -/
theorem cert_PSL_13_2 :
    ∀ r ∈ Finset.Icc 1 2,
      ((1 : ℝ) / 8191 +
        ∑ d ∈ (psl2nOrder 13).divisors.filter (11180715 ≤ ·), (1 : ℝ) / (d : ℝ)) *
        (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 2) (b := 3)
    (N := psl2nOrder 13) (P := 11180715) (R := 1 / 10000)
    (facs := [(2, 78, (397/500 : ℚ)), (3, 8, (347/500 : ℚ)), (5, 3, (117/200 : ℚ)),
              (7, 4, (523/1000 : ℚ)), (11, 1, (9/20 : ℚ)), (13, 1, (213/500 : ℚ)),
              (17, 1, (389/1000 : ℚ)), (23, 1, (44/125 : ℚ)), (31, 2, (319/1000 : ℚ)),
              (73, 1, (6/25 : ℚ)), (89, 1, (28/125 : ℚ)), (127, 1, (199/1000 : ℚ)),
              (8191, 1, (1/20 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by unfold psl2nOrder; decide)
  simpa using rankin_to_coset_fiber_M2 (extra := 1 / 8191) (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact Second-Index Jump certificate for `PSL(14, 2)` (`P₁ = 16383`, `P₂ = 44731051`, `|Out| = 2`). -/
theorem cert_PSL_14_2 :
    ∀ r ∈ Finset.Icc 1 2,
      ((1 : ℝ) / 16383 +
        ∑ d ∈ (psl2nOrder 14).divisors.filter (44731051 ≤ ·), (1 : ℝ) / (d : ℝ)) *
        (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 2) (b := 3)
    (N := psl2nOrder 14) (P := 44731051) (R := 1 / 10000)
    (facs := [(2, 91, (397/500 : ℚ)), (3, 9, (347/500 : ℚ)), (5, 3, (117/200 : ℚ)),
              (7, 4, (523/1000 : ℚ)), (11, 1, (9/20 : ℚ)), (13, 1, (213/500 : ℚ)),
              (17, 1, (389/1000 : ℚ)), (23, 1, (44/125 : ℚ)), (31, 2, (319/1000 : ℚ)),
              (43, 1, (143/500 : ℚ)), (73, 1, (6/25 : ℚ)), (89, 1, (28/125 : ℚ)),
              (127, 2, (199/1000 : ℚ)), (8191, 1, (1/20 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by unfold psl2nOrder; decide)
  simpa using rankin_to_coset_fiber_M2 (extra := 1 / 16383) (by norm_num) htail (by unfold hybridFactor; norm_num)

end ExactCertificates
