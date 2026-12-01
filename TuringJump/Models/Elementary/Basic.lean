module

public import Mathlib.ModelTheory.Skolem
public import Mathlib.ModelTheory.Order
public import Mathlib.SetTheory.ZFC.Ordinal

/-! # Countable elementary membership submodels with actual standard naturals

`Language.order` is used only as syntax for one binary relation. Its symbol is
interpreted as set membership, never as subset or degree order. No order theory,
ZFC theory, or the source fragment T is asserted here.
-/

@[expose] public section
namespace TuringJump.Models
open FirstOrder Cardinal

/-- A separate carrier prevents collision with the subset structure on `ZFSet`. -/
@[ext] structure SetUniverse where
  value : ZFSet

abbrev membershipLanguage := Language.order

instance : membershipLanguage.Structure SetUniverse where
  funMap f := isEmptyElim f
  RelMap r v := match r with
    | .le => (v 0).value ∈ (v 1).value

noncomputable def finiteOrdinal (n : ℕ) : SetUniverse := ⟨(n : Ordinal).toZFSet⟩
noncomputable def omega : SetUniverse := ⟨Ordinal.omega0.toZFSet⟩

theorem finiteOrdinal_injective : Function.Injective finiteOrdinal := by
  intro m n h
  have h' := Ordinal.toZFSet_injective (congrArg SetUniverse.value h)
  exact_mod_cast h'

instance : Infinite SetUniverse := Infinite.of_injective finiteOrdinal finiteOrdinal_injective

theorem mem_omega_iff (x : SetUniverse) :
    x.value ∈ omega.value ↔ ∃ n : ℕ, finiteOrdinal n = x := by
  constructor
  · intro h
    obtain ⟨a, ha, hx⟩ := Ordinal.mem_toZFSet_iff.mp h
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
    exact ⟨n, SetUniverse.ext hx⟩
  · rintro ⟨n, rfl⟩
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)

theorem finiteOrdinal_mem_iff (m n : ℕ) :
    (finiteOrdinal m).value ∈ (finiteOrdinal n).value ↔ m < n := by
  change (m : Ordinal).toZFSet ∈ (n : Ordinal).toZFSet ↔ m < n
  rw [Ordinal.toZFSet_mem_toZFSet_iff]
  exact_mod_cast (Iff.rfl : m < n ↔ m < n)

/-- Include all original parameters, every finite ordinal, and actual omega. -/
noncomputable def seed (p : Set ZFSet) : Set SetUniverse :=
  SetUniverse.mk '' p ∪ Set.range finiteOrdinal ∪ {omega}

theorem exists_countable_elementarySubmodel (p : Set ZFSet) (hp : p.Countable) :
    ∃ S : membershipLanguage.ElementarySubstructure SetUniverse,
      seed p ⊆ S ∧ Cardinal.mk S = ℵ₀ := by
  have hs : (seed p).Countable :=
    (hp.image SetUniverse.mk |>.union (Set.countable_range finiteOrdinal)).union
      (Set.countable_singleton omega)
  have : Countable (seed p) := hs.to_subtype
  obtain ⟨S, hS, hc⟩ := membershipLanguage.exists_elementarySubstructure_card_eq
    (seed p) (ℵ₀ : Cardinal.{1}) le_rfl (by simp)
    (by simp) (by simp)
  exact ⟨S, hS, by simpa using hc⟩

theorem parameters_mem_seed {p : Set ZFSet} {x : ZFSet} (hx : x ∈ p) :
    SetUniverse.mk x ∈ seed p :=
  Or.inl (Or.inl ⟨x, hx, rfl⟩)

theorem finiteOrdinal_mem_seed (p : Set ZFSet) (n : ℕ) :
    finiteOrdinal n ∈ seed p := Or.inl (Or.inr ⟨n, rfl⟩)

theorem omega_mem_seed (p : Set ZFSet) : omega ∈ seed p := Or.inr rfl

/-- The actual membership domain below the distinguished ambient omega. -/
def InternalOmega (S : membershipLanguage.ElementarySubstructure SetUniverse) :=
  {x : S // x.val.value ∈ omega.value}

/-- Every finite ordinal belongs to omega, as an actual set. -/
theorem finiteOrdinal_mem_omega (n : ℕ) : (finiteOrdinal n).value ∈ omega.value :=
  (mem_omega_iff _).mpr ⟨n, rfl⟩


/-- The cardinal conclusion supplies ordinary external countability. -/
theorem countable_of_card_eq
    (S : membershipLanguage.ElementarySubstructure SetUniverse) (hc : Cardinal.mk S = ℵ₀) :
    Countable S := Cardinal.mk_le_aleph0_iff.mp hc.le

/-- Constructed from the finite ordinals, rather than assumed standardness. -/
noncomputable def natEquiv (S : membershipLanguage.ElementarySubstructure SetUniverse)
    (hn : ∀ n, finiteOrdinal n ∈ S) : ℕ ≃ InternalOmega S :=
  Equiv.ofBijective
    (fun n => ⟨⟨finiteOrdinal n, hn n⟩, finiteOrdinal_mem_omega n⟩)
    ⟨fun m n h => finiteOrdinal_injective (congrArg (fun x => x.val.val) h), by
      intro x
      obtain ⟨n, hn⟩ := (mem_omega_iff x.val.val).mp x.property
      exact ⟨n, Subtype.ext (Subtype.ext hn)⟩⟩


end TuringJump.Models
