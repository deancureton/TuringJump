module

public import TuringJump.Computability.RelativeCode.Joint
public import TuringJump.Computability.Enumerable.Decidable

/-! # Actual total-index presentations below a characteristic oracle

Guards describe total binary-valued programs and are proved equivalent to
finite oracle-computation certificates. They do not enumerate total programs
effectively or identify arbitrary partial-function degrees with set degrees.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding

open Encodable



/-- The set represented by output one; meaningful as an oracle representative
once the separately stated total-binary guard has been checked. -/
def indexedSet (Y : Set ℕ) (e : ℕ) : Set ℕ :=
  {n | 1 ∈ RelativeCode.evalNat (oracle Y) e n}

def TotalBinary (Y : Set ℕ) (e : ℕ) : Prop :=
  ∀ n, ∃ b : Bool, RelativeCode.evalNat (oracle Y) e n = Part.some (Bool.toNat b)

def binaryResult (o : Option ℕ) : Bool :=
  o.isSome && decide (o.getD 2 = 0 ∨ o.getD 2 = 1)

theorem primrec_binaryResult : Primrec binaryResult := by
  have hv : Primrec (fun o : Option ℕ => o.getD 2) :=
    Primrec.option_getD.comp .id (.const 2)
  exact Primrec.and.comp Primrec.option_isSome
    ((PrimrecPred.or (Primrec.eq.comp hv (.const 0))
      (Primrec.eq.comp hv (.const 1))).decide)

theorem binaryResult_eq_true_iff (o : Option ℕ) :
    binaryResult o = true ↔ ∃ b : Bool, o = some (Bool.toNat b) := by
  cases o with
  | none => simp [binaryResult]
  | some n =>
    constructor
    · intro h
      have hn : n = 0 ∨ n = 1 := by simpa [binaryResult] using h
      rcases hn with rfl | rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    · rintro ⟨b,hb⟩
      cases b <;> cases hb <;> decide

noncomputable def totalBinaryTest (Y : Set ℕ) (p : ℕ × (ℕ × ℕ)) : Bool :=
  binaryResult (RelativeCode.evalApprox (characteristic Y) (Nat.pair p.1 p.2.1) p.2.2)

theorem computableIn_totalBinaryTest (Y : Set ℕ) :
    ComputableIn {oracle Y} (totalBinaryTest Y) := by
  have ha : Primrec (fun p : ℕ × (ℕ × ℕ) => (Nat.pair p.1 p.2.1,p.2.2)) :=
    (Primrec₂.natPair.comp .fst (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)
  have h := computableIn_comp_general primrec_binaryResult.computableIn
    (computableIn_comp_general (RelativeCode.computableIn_evalApprox (characteristic Y))
      ha.computableIn)
  exact h.of_eq (fun _ => rfl)

/-- A genuine Pi-two guard with an actual jointly computable finite verifier. -/
theorem totalBinary_iff (Y : Set ℕ) (e : ℕ) :
    TotalBinary Y e ↔ ∀ n, ∃ fuel, totalBinaryTest Y (e,(n,fuel)) = true := by
  constructor
  · intro h n
    obtain ⟨b,hb⟩ := h n
    have hv : Bool.toNat b ∈ RelativeCode.evalNat (oracle Y)
        (Nat.pair e n).unpair.1 (Nat.pair e n).unpair.2 := by
      simp only [Nat.unpair_pair,hb]
      exact Part.mem_some _
    obtain ⟨fuel,hf⟩ := RelativeCode.evalApprox_complete (characteristic Y) hv
    exact ⟨fuel,(binaryResult_eq_true_iff _).mpr ⟨b,Option.mem_def.mp hf⟩⟩
  · intro h n
    obtain ⟨fuel,hf⟩ := h n
    obtain ⟨b,hb⟩ := (binaryResult_eq_true_iff _).mp hf
    have hv := RelativeCode.evalApprox_sound (characteristic Y) (Option.mem_def.mpr hb)
    refine ⟨b,Part.eq_some_iff.mpr ?_⟩
    change Bool.toNat b ∈ RelativeCode.evalNat
      (fun n => Part.some (characteristic Y n)) e n
    simpa only [Nat.unpair_pair] using hv

theorem evalNat_eq_oracle_indexedSet (Y : Set ℕ) (e : ℕ) (he : TotalBinary Y e) :
    RelativeCode.evalNat (oracle Y) e = oracle (indexedSet Y e) := by
  funext n
  obtain ⟨b,hb⟩ := he n
  classical
  cases b <;> simp [oracle,characteristic,indexedSet,hb,Bool.toNat] at hb ⊢

theorem indexedSet_reducible (Y : Set ℕ) (e : ℕ) (he : TotalBinary Y e) :
    SetReducible (indexedSet Y e) Y := by
  have h := RelativeCode.evalNat_recursiveIn (oracle Y) e
  rw [evalNat_eq_oracle_indexedSet Y e he] at h
  exact RecursiveIn.iff_nat.mpr h

/-- Every original below-Y set has a genuine total binary program index. -/
theorem exists_totalBinary_index {X Y : Set ℕ} (h : SetReducible X Y) :
    ∃ e, TotalBinary Y e ∧ indexedSet Y e = X := by
  obtain ⟨e,he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp h
  refine ⟨e,?_,?_⟩
  · intro n
    classical
    by_cases hn : n ∈ X
    · exact ⟨true,by simp [he,oracle,characteristic,hn,Bool.toNat]⟩
    · exact ⟨false,by simp [he,oracle,characteristic,hn,Bool.toNat]⟩
  · ext n
    simp only [indexedSet,Set.mem_ofPred_eq,he,mem_oracle_iff,
      eq_comm (a := 1),characteristic_eq_one_iff]

def agreementResult (p : Option ℕ × Option ℕ) : Bool :=
  p.1.isSome && decide (p.1 = p.2)

theorem primrec_agreementResult : Primrec agreementResult :=
  Primrec.and.comp (Primrec.option_isSome.comp .fst) (Primrec.eq.decide)

theorem agreementResult_eq_true_iff (p : Option ℕ × Option ℕ) :
    agreementResult p = true ↔ ∃ y, p.1 = some y ∧ p.2 = some y := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [agreementResult,eq_comm]

abbrev OrderInput := ℕ × (ℕ × (ℕ × (ℕ × ℕ)))

/-- Input layout is (left index,right index,reduction index,input,two fuels). -/
noncomputable def orderTest (Y : Set ℕ) (p : OrderInput) : Bool :=
  agreementResult
    (RelativeCode.evalApprox (characteristic Y)
      (Nat.pair p.1 p.2.2.2.1) p.2.2.2.2.unpair.1,
     RelativeCode.evalApprox (characteristic Y)
      (Nat.pair (RelativeCode.substIndex2 p.2.1 p.2.2.1) p.2.2.2.1) p.2.2.2.2.unpair.2)

theorem computableIn_orderTest (Y : Set ℕ) :
    ComputableIn {oracle Y} (orderTest Y) := by
  have he : Primrec (fun p : OrderInput => p.1) := .fst
  have hf : Primrec (fun p : OrderInput => p.2.1) := Primrec.fst.comp .snd
  have hd : Primrec (fun p : OrderInput => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  have hn : Primrec (fun p : OrderInput => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have hw : Primrec (fun p : OrderInput => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have hargs₀ := (Primrec₂.natPair.comp he hn).pair
    ((Primrec.fst.comp Primrec.unpair).comp hw)
  have hargs₁ := (Primrec₂.natPair.comp (RelativeCode.primrec_substIndex2.comp hf hd) hn).pair
    ((Primrec.snd.comp Primrec.unpair).comp hw)
  have h₀ := computableIn_comp_general (RelativeCode.computableIn_evalApprox (characteristic Y))
    hargs₀.computableIn
  have h₁ := computableIn_comp_general (RelativeCode.computableIn_evalApprox (characteristic Y))
    hargs₁.computableIn
  have h := computableIn_comp_general primrec_agreementResult.computableIn
    (computableIn_pair_general h₀ h₁)
  exact h.of_eq (fun _ => rfl)

/-- The actual guarded degree comparison has a Sigma-three presentation.
All indices and certificates are numeric inputs to one Y-computed verifier. -/
theorem indexedSet_reducible_iff (Y : Set ℕ) (e f : ℕ)
    (he : TotalBinary Y e) (hf : TotalBinary Y f) :
    SetReducible (indexedSet Y e) (indexedSet Y f) ↔
      ∃ d, ∀ n, ∃ witness, orderTest Y (e,(f,(d,(n,witness)))) = true := by
  have heval := evalNat_eq_oracle_indexedSet Y e he
  have hfval := evalNat_eq_oracle_indexedSet Y f hf
  constructor
  · intro h
    obtain ⟨d,hd⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp h
    have hcomp : RelativeCode.evalNat (oracle Y) (RelativeCode.substIndex2 f d) =
        oracle (indexedSet Y e) := by
      rw [RelativeCode.evalNat_substIndex2,hfval]
      exact hd
    refine ⟨d,?_⟩
    intro n
    let y := characteristic (indexedSet Y e) n
    have hr₀ : y ∈ RelativeCode.evalNat (oracle Y)
        (Nat.pair e n).unpair.1 (Nat.pair e n).unpair.2 := by
      simp only [Nat.unpair_pair,heval]
      exact Part.mem_some _
    have hr₁ : y ∈ RelativeCode.evalNat (oracle Y)
        (Nat.pair (RelativeCode.substIndex2 f d) n).unpair.1
        (Nat.pair (RelativeCode.substIndex2 f d) n).unpair.2 := by
      simp only [Nat.unpair_pair,hcomp]
      exact Part.mem_some _
    obtain ⟨s,hs⟩ := RelativeCode.evalApprox_complete (characteristic Y) hr₀
    obtain ⟨t,ht⟩ := RelativeCode.evalApprox_complete (characteristic Y) hr₁
    refine ⟨Nat.pair s t,(agreementResult_eq_true_iff _).mpr ?_⟩
    exact ⟨y,by simpa only [Nat.unpair_pair] using Option.mem_def.mp hs,
      by simpa only [Nat.unpair_pair] using Option.mem_def.mp ht⟩
  · rintro ⟨d,hd⟩
    have hrec : RecursiveIn {oracle (indexedSet Y f)}
        (RelativeCode.evalNat (oracle (indexedSet Y f)) d) :=
      RecursiveIn.iff_nat.mpr (RelativeCode.evalNat_recursiveIn _ _)
    apply hrec.of_eq_tot
    intro n
    obtain ⟨w,hw⟩ := hd n
    obtain ⟨y,hy₀,hy₁⟩ := (agreementResult_eq_true_iff _).mp hw
    have hr₀ := RelativeCode.evalApprox_sound (characteristic Y) (Option.mem_def.mpr hy₀)
    have hr₁ := RelativeCode.evalApprox_sound (characteristic Y) (Option.mem_def.mpr hy₁)
    simp only [Nat.unpair_pair] at hr₀ hr₁
    change y ∈ RelativeCode.evalNat (oracle Y) e n at hr₀
    change y ∈ RelativeCode.evalNat (oracle Y) (RelativeCode.substIndex2 f d) n at hr₁
    rw [heval] at hr₀
    rw [RelativeCode.evalNat_substIndex2,hfval] at hr₁
    exact (mem_oracle_iff _ _ _).mp hr₀ ▸ hr₁

end TuringJump.Coding
