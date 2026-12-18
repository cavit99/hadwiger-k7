import Lean

/- Generates ordinary theorem terms from a dependency-sliced proof.
   Each input clause is written in continuation form.  An invalid
   generator output fails kernel checking, not a trusted oracle. -/
open Lean Elab Command

namespace Section6Pilot.Fast

structure Row where
  idx : Nat
  lits : Array Int
  hints : Array Nat
  deriving Inhabited

def parse (s : String) : CommandElabM (Array Row) := do
  let mut out := #[]
  for l in s.splitOn "\n" do
    if l.isEmpty then continue
    let xs := (l.splitOn " ").map String.toInt!
    let (ls,rest) := xs.tail.span (· != 0)
    out := out.push ⟨xs.head!.toNat, ls.toArray, (rest.tail.map Int.toNat).toArray⟩
  return out

def arr (a b : Expr) := mkForall .anonymous .default a b
def lam (a b : Expr) := mkLambda .anonymous .default a b
def bot := mkConst ``False
def atom (d : Nat) (x : Int) := mkApp (mkBVar d) (mkRawNatLit x.natAbs)
def denied (d : Nat) (x : Int) :=
  if x < 0 then atom d x else mkApp (mkConst ``Not) (atom d x)
def clause (xs : Array Int) (d : Nat) : Expr := Id.run do
  let mut e := bot
  for i in [:xs.size] do
    let j := xs.size-1-i
    e := arr (denied (d+j) xs[j]!) e
  return e

def pairTree (xs : Array Expr) : Expr := Id.run do
  let mut layer := xs
  for _ in [:xs.size] do
    if layer.size <= 1 then break
    let mut dst := #[]
    for i in [:layer.size:2] do
      dst := dst.push (if i+1 < layer.size then mkApp2 (mkConst ``And) layer[i]! layer[i+1]! else layer[i]!)
    layer := dst
  return layer[0]!

def project (n i : Nat) : Expr := Id.run do
  let mut m := n
  let mut j := i
  let mut path := #[]
  for _ in [:n] do
    if m <= 1 then break
    if j%2 == 1 || j+1 < m then path := path.push (j%2)
    m := (m+1)/2
    j := j/2
  return path.reverse.foldl (fun e b => Expr.proj ``And b e) (mkBVar 0)

def proveRow (r : Row) (refs : Std.HashMap Nat (Array Int × Expr)) : CommandElabM Expr := do
  let mut trail : Std.HashMap Int Nat := {}
  let mut wrap : Array (Int × Expr) := #[]
  for x in r.lits do trail := trail.insert x trail.size
  let mut d := r.lits.size
  let mut result := bot
  for ref in r.hints do
    let some (xs,pr) := refs[ref]? | throwError "missing clause {ref}"
    let openLits := xs.filter fun x => !trail.contains x
    if openLits.size > 1 then throwError "not a unit at {r.idx}"
    let off := openLits.size
    let mut app := pr.liftLooseBVars 0 (d+off)
    for x in xs do
      match trail[x]? with
      | some j => app := mkApp app (mkBVar (d+off-1-j))
      | none => app := mkApp app (mkBVar 0)
    if off == 0 then
      result := app
      break
    let x := openLits[0]!
    let mut pf := lam (denied (d+1) x) app
    if x > 0 then pf := mkApp2 (mkConst ``Classical.byContradiction) (atom (d+1) x) pf
    wrap := wrap.push (-x,pf)
    trail := trail.insert (-x) d
    d := d+1
  for (x,pf) in wrap.reverse do
    result := mkApp (lam (denied d x) result) pf
    d := d-1
  for x in r.lits.reverse do
    result := lam (denied d x) result
    d := d-1
  return result

def build (nm : Name) (rows : Array Row) : CommandElabM Unit := do
  let base := rows.filter (·.hints.isEmpty)
  let ptype := arr (mkConst ``Nat) (mkSort .zero)
  let req := pairTree (base.map fun r => clause r.lits 0)
  let root := nm ++ `Inputs
  liftCoreM <| addDecl (.defnDecl {name:=root,levelParams:=[],type:=arr ptype (mkSort .zero), value:=lam ptype req,hints:=ReducibilityHints.abbrev,safety:=.safe})
  let hyp := mkApp (mkConst root) (mkBVar 0)
  let mut refs : Std.HashMap Nat (Array Int × Expr) := {}
  for j in [:base.size] do
    let r := base[j]!
    refs := refs.insert r.idx (r.lits, project base.size j)
  for r in rows do
    if r.hints.isEmpty then continue
    let name := nm ++ (if r.lits.isEmpty then `unsat else .mkSimple s!"step{r.idx}")
    let value ← proveRow r refs
    liftCoreM <| addDecl (.thmDecl {name,levelParams:=[], type:=arr ptype (arr hyp (clause r.lits 1)), value:=lam ptype (lam hyp value)})
    refs := refs.insert r.idx (r.lits,mkApp2 (mkConst name) (mkBVar 1) (mkBVar 0))

elab "rup_core " n:ident " from " f:str : command => do
  build n.getId (← parse (← IO.FS.readFile f.getString))

end Section6Pilot.Fast
