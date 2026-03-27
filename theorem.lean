namespace L81

-- Syntac
inductive Typ where
/-- The base type `ο` (omicron) -/
| base : Typ
/-- Function type `τ₁ → τ₂` -/
| ar : Typ → Typ → Typ

inductive Term : List Typ → Typ → Type where
| var (n : Nat) (h : Γ[n]? = some τ := by rfl) : Term Γ τ
| lam (t : Term (τ₁::Γ) τ₂) : Term Γ (.ar τ₁ τ₂)
| app (s : Term Γ (.ar τ₁ τ₂)) (t : Term Γ τ₁) : Term Γ τ₂

attribute [pp_nodot] Term.lam Term.app

-- Semantic Interpretations
def semTyp : Typ → Type
| .base => Bool
| .ar τ₁ τ₂ => semTyp τ₁ → semTyp τ₂

-- Term Environments
abbrev Env (Γ : List Typ) :=
  (n : Nat) → semTyp (Γ.getD n .base)

abbrev Env.extend {Γ τ} (ρ : Env Γ) (x : semTyp τ) : Env (τ :: Γ)
| 0     => x
| n + 1 => ρ n
infixr:67 " :+: " => fun t ρ => Env.extend ρ t

-- Note: Γ.getD n .base returns Γ[n] if n < Γ.length and `Typ.base` otherwise.
def semTerm {Γ} (ρ : Env Γ) (t : Term Γ τ) : semTyp τ :=
  match t with
  | .var n h =>
    ((by simp [h]) : semTyp (Γ.getD n .base) = semTyp τ)
    ▸ ρ n
  | .lam t => fun v => semTerm (v:+:ρ) t
  | .app s t => (semTerm ρ s) (semTerm ρ t)


open Typ
open Term

-- Church Encodings : Booleans & non-triviality of the booleans
abbrev chBool : Typ := ar base (ar base base)
def lambdaTrue : Term [] chBool := lam (lam (var 0))
def lambdaFalse : Term [] chBool := lam (lam (var 1))

-- Non-triviality
def non_triviality_of_booleans : semTerm ρ lambdaTrue ≠ semTerm ρ lambdaFalse := by
  intro assm
  simp [lambdaTrue, lambdaFalse, semTerm, Env.extend] at assm
  have : (fun x y : Bool => y) = (fun x y => x) := by simpa [lambdaTrue, lambdaFalse, semTerm, Env.extend] using assm
  have := fun x => congrFun (congrFun this x)
  contradiction

-- Natural numbers
abbrev chNat (τ : Typ) := ar (ar τ τ) (ar τ τ)
def zero : Term Γ (chNat τ)  := lam (lam (var 0))
def add : Term Γ (ar (chNat τ) (ar (chNat τ) (chNat τ)))
  := lam (lam (lam (lam
      (app (app (var 3) (var 1))
      (app (app (var 2) (var 1)) (var 0))))))

-- Strings
abbrev chStr (τ : Typ) := ar (ar τ τ) (ar (ar τ τ) (ar τ τ))

def empty : Term Γ (chStr τ) := lam (lam (lam (var 0)))
def concat : Term Γ (ar (chStr τ) (ar (chStr τ) (chStr τ)))
  := lam (lam
      (lam (lam (lam
        (app
          (app (app (var 4) (var 2)) (var 1))
          (app
            (app (app (var 3) (var 2)) (var 1))
            (var 0)))))))
def nought : Term Γ (chStr τ) := lam (lam (lam (app (var 1) (var 0))))
def one : Term Γ (chStr τ) := lam (lam (lam (app (var 2) (var 0))))

def lambdaStr : List Bool → Term Γ (chStr τ)
| [] => empty
| true::xs => app (app concat one) (lambdaStr xs)
| false::xs => app (app concat nought) (lambdaStr xs)

-- Monoid is a type paired with an associative operations with identity
class Monoid (τ : Type) where
  id : τ
  op : τ → τ → τ
  assoc : ∀x y z, op (op x y) z = op x (op y z)
  iden_left : ∀x, op id x = x
  iden_right : ∀x, op x id = x

-- This definition can be useful. (Closed terms)
abbrev semTermClosed (t : Term [] τ) : semTyp τ :=
  semTerm (Γ := []) (fun _ => false) t

instance Mon_chStr : Monoid (semTyp (chStr τ)) where
  id := semTermClosed empty
  op := semTermClosed concat
  assoc := fun x y z => by rfl
  iden_left := fun x => by rfl
  iden_right := fun x => by rfl

-- Monoid homomorphisms preserve structure of op and indentity
class MonoidHomomorphism (τ υ : Type) [Monoid τ] [Monoid υ] where
  map : τ → υ
  preserve_id : map Monoid.id = Monoid.id
  functoriality : ∀x y : τ, map (Monoid.op x y) = Monoid.op (map x) (map y)

instance Mon_List : Monoid (List τ) where
  id := []
  op := List.append
  assoc := List.append_assoc
  iden_right := List.append_nil
  iden_left := List.nil_append

instance Hom_φ : MonoidHomomorphism (List Bool) (semTyp (chStr υ)) where
  map := semTermClosed ∘ lambdaStr
  preserve_id := by simp [semTerm, lambdaStr, empty, Env.extend, Mon_chStr]
  functoriality := by
    intro x
    induction x with
    | nil => intro ys; rfl
    | cons b xs ih =>
      intro ys
      have ih := ih ys
      simp
      cases b with
      | true =>
        simp [lambdaStr, semTerm]
        repeat rw [← semTermClosed]
        have : (@Mon_chStr υ).op = semTermClosed concat := by rfl
        repeat rw [← this]
        rw [Monoid.assoc]
        exact congrArg (Monoid.op (semTermClosed one)) ih
      | false => -- Analogous proof
        simp [lambdaStr, semTerm]
        repeat rw [← semTermClosed]
        have : (@Mon_chStr υ).op = semTermClosed concat := by rfl
        repeat rw [← this]
        rw [Monoid.assoc]
        exact congrArg (Monoid.op (semTermClosed nought)) ih

def regularity : ∀τ, ∀t : Term [] (ar (chStr τ) chBool), ∀ w,
  semTermClosed (app t (lambdaStr w)) = semTermClosed lambdaTrue
  ↔ (semTermClosed t) (Hom_φ.map w) = semTermClosed lambdaTrue :=
  by exact fun τ t w => Eq.to_iff rfl

-- Or if you wanted it exactly in the form of Theorem 2
def regularity2 : ∀τ, ∀t : Term [] (ar (chStr τ) chBool), ∀ w,
  semTermClosed (app t (lambdaStr w)) = semTermClosed lambdaTrue
  ↔ ∃p : {x // (semTermClosed t) (x) = semTermClosed lambdaTrue}, p.val = Hom_φ.map w :=
  fun τ t w => by
    unfold Hom_φ
    simp only [Function.comp_apply, Subtype.exists, exists_prop, exists_eq_right]
    exact Eq.to_iff rfl

-- Semantic Types are finite:
-- We require this for correspondence between *finite* monoids and regular languages

-- A type is finite if it has a split monic mapping into a (finite) list on some support type
class Finite (τ : Type) where
  support_ty : Type
  decidable : DecidableEq support_ty
  support : List support_ty
  mapping : τ → {s // s ∈ support}
  retract : {s // s ∈ support} → τ
  split_monic : retract ∘ mapping = id

-- These proofs are quite thorough as I don't use the existing Fin type / List.ofFn function.
-- A simpler set of proofs could use Fin in place of support_ty.
-- Meaning decidable is automatic and conversion between functions and vectors/lists is predefined

def semTypFinite : ∀τ : Typ, Finite (semTyp τ)
| .base => {
  support_ty := Bool,
  decidable := Bool.decEq
  support := [true, false],
  mapping := fun b => ⟨b, by simp⟩
  retract := Subtype.val
  split_monic := by rfl}
| .ar τ₁ τ₂ =>
  let fin₁ := semTypFinite τ₁
  let fin₂ := semTypFinite τ₂
  have a := fin₁.decidable
  have b := fin₂.decidable

  let vec_attach {α} (xs : List α):= List.length_attach ▸ List.size_toArray ▸ xs.attach.toArray.toVector

  let support := (List.finRange fin₁.support.length).foldr (fun id funcs =>
        funcs.flatMap (fun func => fin₂.support.attach.map (func.set id ·))
    ) []

  let completeness : ∀v, v ∈ support := sorry

  let mapping f : {s // s ∈ support} :=
      ⟨((vec_attach fin₁.support).map (fin₂.mapping ∘ f ∘ fin₁.retract)),
      by simp [completeness]⟩

  -- Lemmas
  let id_of := fun t₁ =>
    (fin₁.support.finIdxOf? (fin₁.mapping t₁).val).get (by
        have := (fin₁.mapping t₁).property
        sorry)
  have id_of_get : ∀t₁, fin₁.support.attach[id_of t₁] = fin₁.mapping t₁ := sorry

  let retract (s : {s // s ∈ support}) t₁ :=
      fin₂.retract ⟨s.val.get (id_of t₁),
      by sorry⟩
      -- Struggling a bit with the annoying indexes and vectors and attaching getting in the way
      -- Surely there is a less chaotic way to represent the index of a vector,
      -- but I can't seem to find the right lemmas in the base Lean libraries to do so without quite a bit of work

  let split_monic : retract ∘ mapping = id := by
      funext f t₁
      rw [Function.comp_apply, id]
      have i : Fin (fin₁.support.length) := (fin₁.support.finIdxOf? (fin₁.mapping t₁).val).getD
        ⟨0, List.length_pos_of_mem (fin₁.mapping t₁).property⟩ -- Get index of m₁ t₁
      calc retract (mapping f) t₁
      = fin₂.retract ((fin₂.mapping ∘ f ∘ fin₁.retract) fin₁.support.attach[id_of t₁]) := sorry
      _ = fin₂.retract ((fin₂.mapping ∘ f ∘ fin₁.retract) (fin₁.mapping t₁)) := sorry
      _ = f t₁ :=
        have := congrFun (fin₁.split_monic) t₁
        have := congrFun (fin₂.split_monic) (f t₁)
        by simp_all [Function.comp_apply]

  {support_ty := Vector ({s // s ∈ fin₂.support}) fin₁.support.length,
    decidable := Vector.instDecidableEq,
    support, mapping, retract, split_monic}

def natInfinite : (Finite Nat) → Empty
| {support, mapping, retract, split_monic, ..} =>
  let retracts : List Nat := support.attach.map retract
  have support_is_retract : ∀d : {s // s ∈ support}, ∃m ∈ retracts, retract d = m := by
    intro d
    have : d ∈ support.attach := List.mem_attach support d
    have : retract d ∈ retracts := List.mem_map_of_mem this
    exact exists_eq_right'.mpr this

  let max := retracts.max?.getD 0
  let succ := 1 + max
  have succ_not_in_support : succ ∉ retracts := fun assm =>
    have := calc
      1 = 1 + max - max := by simp
      _ = succ - max := by rfl
      _ = succ - retracts.max?.getD 0 := by rfl
      _ ≤ retracts.max?.getD 0 - retracts.max?.getD 0 :=
          Nat.sub_le_sub_right (List.le_max?_getD_of_mem assm) (retracts.max?.getD 0)
      _ = 0 := Nat.sub_self (retracts.max?.getD 0)
    by contradiction

  have : succ ∈ retracts := by
    cases support_is_retract (mapping succ) with
    | intro m p =>
      have : succ = m := calc
        succ = retract (mapping succ) := (congrFun split_monic succ).symm
        _ = m := p.2
      rw [this]
      exact p.1

  by contradiction



-- A type is finite if it has a split monic mapping into a (finite) list on some support type
class Finite2 (τ : Type) where
  cardinality : Nat
  mapping : τ → Fin cardinality
  retract : Fin cardinality → τ
  split_monic : retract ∘ mapping = id

-- This is just an instance of my previous definition
def finite_instance : ∀τ, Finite2 τ → Finite τ
| τ, {cardinality, mapping, retract, split_monic} => {
  support_ty := Nat
  decidable := Nat.decEq
  support := List.range cardinality
  mapping := fun t => ⟨mapping t, List.mem_range.mpr (mapping t).isLt⟩
  retract := fun ⟨v, p⟩ => retract (Fin.mk v (List.mem_range.mp p))
  split_monic := by funext x; exact congrFun split_monic x
}
