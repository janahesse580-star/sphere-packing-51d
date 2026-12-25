module

public import PackingM.Endpoints
public import PackingM.Powers
public import PackingM.Scalar

/-! Contract only the origin feature. The nonzero part of the kernel,
including every angular polynomial, remains definitionally unchanged. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace MPlus
noncomputable section
open PackingBase PackingBase.Form PackingM PackingM.Mixed

def shrinkRow (u : PosRat) (r : Row) : Row :=
  ⟨r.m, u.n*r.o, u.d*r.a, u.d*r.b, u.d*r.c⟩

def scaled (u : PosRat) (x : Value) : Value :=
  ⟨u.n*x.n,u.d*x.d⟩

theorem scaled_val (u : PosRat) (x : Value) : (scaled u x).val = u.val*x.val := by
  simp only [scaled,Value.val,PosRat.val,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  rw [div_mul_div_comm]

def contract (u : PosRat) (K : Terms) : Terms where
  rows := K.rows.map (fun row => row.map (shrinkRow u))
  den := u.d^2 * K.den
  charge := scaled u (scaled u K.charge)
  cx := scaled u K.cx
  cy := scaled u K.cy
  cz := scaled u K.cz
  phi := K.phi

theorem linear (u : PosRat) (K : Terms) (x : ℝ) :
    (contract u K).origin x = u.val * K.origin x := by
  simp only [Terms.origin,contract,scaled_val]
  ring

theorem quadratic (u : PosRat) (K : Terms) :
    (contract u K).charge.val = u.val^2 * K.charge.val := by
  simp only [contract,scaled_val]
  ring

def edit (D : Input) (u cost : PosRat) : Input :=
  { D with ang := { D.ang with T := contract u D.ang.T }, S₀ := cost }

theorem unchanged (D : Input) (u cost : PosRat) (x y z : ℝ) :
    (edit D u cost).ang.amount x y z = D.ang.amount x y z := rfl

theorem new_charge {n : ℕ} {D : Input} {u cost : PosRat} (hd : Input.Basic n D)
    (hc : Input.Basic n (edit D u cost)) :
    cost.val = u.val^2 * D.S₀.val := by
  have h := identity hd.charge 0
  have k := identity hc.charge 0
  simp only [Form.eval,Value.ev,PosRat.ev] at h k
  change D.g.val * (contract u D.ang.T).charge.val = cost.val at k
  rw [← k,quadratic,← h]
  ring

#print axioms scaled_val
#print axioms linear
#print axioms quadratic
#print axioms unchanged
#print axioms new_charge

end
end MPlus
