import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127196__k13
open PEqualNP.CircuitLowerBounds
section
open List
abbrev B:=Bool
abbrev L:=List
abbrev LN:=L Nat
abbrev N3:=Nat×Nat×Nat
abbrev N4:=Nat×Nat×Nat×Nat
abbrev a3:=BitVec 64
abbrev a4:=Fin 64
abbrev G3 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)
abbrev F2 (g:Gate):Prop:=G3 g/\g.inputs.length<=2
def a5:a3:=0
def a6:a3:=BitVec.allOnes 64
def a7 (a:a3):a3:= ~~~a
def a8 (d:Nat) (a b:a3):a3:=if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a&&& ~~~b else ~~~a&&&b
def a9 (a:a3):Prop:=a≠a5/\a≠a6
def b1 (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
def b2 {t} (s:B) (x:t) (l:L t):L t:=if s then x::l else l
theorem be {a b}:Nat.beq a b=true->a=b:=Nat.eq_of_beq_eq_true
theorem bf:(false=true)=False:=by decide
theorem ba {a b}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
theorem bo {a b}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
theorem bn {a}:((!a)=true)=(a=false):=Bool.not_eq_true' a
theorem bl {a b}:(Nat.blt a b=true)=(a<b):=Nat.blt_eq
theorem bz (i):(0:Nat).testBit i=false:=Nat.zero_testBit i
theorem gd {t} (l:L t) (i:Nat) (d:t):l.getD i d=l[i]?.getD d:=getD_eq_getElem?_getD
theorem eqb {a b:Nat} (h:∀ i,a.testBit i=b.testBit i):a=b:=Nat.eq_of_testBit_eq h
theorem mc {t} {a b:t} {l:L t}:a ∈ b::l↔a=b\/a ∈ l:=mem_cons
theorem mm {t u} {f:t->u} {l:L t} {b:u}:b ∈ l.map f↔∃ a ∈ l,f a=b:=mem_map
theorem ms {t} {a b:t}:a ∈ [b]↔a=b:=mem_singleton
theorem ma {t} {a:t} {s r:L t}:a ∈ s++r↔a ∈ s\/a ∈ r:=mem_append
theorem nc {t} {a:t} {l:L t}:(a::l).Nodup↔a ∉ l/\l.Nodup:=nodup_cons
theorem ae {t} {p:t->B} {l:L t}:l.all p=true↔∀ x ∈ l,p x=true:=all_eq_true
theorem an {t} {p:t->B} {l:L t}:l.any p=true↔∃ x ∈ l,p x=true:=any_eq_true
theorem m3m {t u} {f:t->u} {a:t} {l:L t} (h:a ∈ l):f a ∈ l.map f:=mem_map_of_mem h
theorem lc {t} (a:t) (l:L t):(a::l).length=l.length+1:=rfl
theorem mp {t u} (f:t->u) (a:t) (l:L t):(a::l).map f=f a::l.map f:=rfl
theorem bct {t} (a b:t):(bif true then a else b)=a:=rfl
theorem bcf {t} (a b:t):(bif false then a else b)=b:=rfl
theorem bta (a:B):(true&&a)=a:=Bool.true_and a
theorem bfa (a:B):(false&&a)=false:=Bool.false_and a
theorem bat (a:B):(a&&true)=a:=Bool.and_true a
theorem baf (a:B):(a&&false)=false:=Bool.and_false a
theorem bfo (a:B):(false||a)=a:=Bool.false_or a
theorem bof (a:B):(a||false)=a:=Bool.or_false a
theorem bnt:(!true)=false:=rfl
theorem bnf:(!false)=true:=rfl
theorem m2o (n:Nat):n%2=0\/n%2=1:=Nat.mod_two_eq_zero_or_one n
theorem pl {a b:Nat} (h:a<=b):2^a<=2^b:=Nat.pow_le_pow_right (by decide) h
theorem dt:decide True=true:=rfl
theorem df:decide False=false:=rfl
theorem it_ {t} (a b:t):(if True then a else b)=a:=ite_true a b
theorem if_ {t} (a b:t):(if False then a else b)=b:=ite_false a b
theorem cm {t} [BEq t] [LawfulBEq t] {l:L t} {a:t}:l.contains a=decide (a ∈ l):=by simp only [contains_eq_mem]
theorem bq {t} [BEq t] [LawfulBEq t] {a b:t}:(a==b)=true↔a=b:=beq_iff_eq
theorem a0s {s t:LN} (p:s.Perm t):s.sum=t.sum:=by
 induction p with | nil=>rfl | cons _ _ h=>simp only [sum_cons,h] | swap=>simp only [sum_cons];omega | trans _ _ a b=>exact a.trans b
theorem a0l {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->(∀ x ∈ s,x ∈ r)->s.length<=r.length
 | [],_,_,_=>Nat.zero_le _
 | x::_,r,d,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have h1:=(perm_cons_erase (u x (.head _))).length_eq
  have h2:=a0l nx fun y h=>(mem_erase_of_ne fun e:y=x=>hx (e▸h)).mpr (u y (.tail _ h));simp only [lc] at h1 ⊢;omega
theorem a0 {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->s.length=r.length->(∀ x ∈ s,x ∈ r)->s.Perm r
 | [],[],_,_,_=>.nil
 | [],_::_,_,h,_=>by cases h
 | x::_,r,d,l,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have p:=(perm_cons_erase (u x (.head _))).symm;have h:=p.length_eq
  exact (Perm.cons x (a0 nx (by simp only [lc] at l h;omega) fun y hy=>(mem_erase_of_ne fun e:y=x=>hx (e▸hy)).mpr (u y (.tail _ hy)))).trans p
theorem a2 {t u} {f:t->u}:∀ {l:L t},l.Nodup->(∀ x ∈ l,∀ y ∈ l,f x=f y->x=y)->(l.map f).Nodup
 | [],_,_=>.nil
 | x::_,d,j=>by
  obtain ⟨hx,nx⟩:=nc.mp d
  exact nc.mpr ⟨fun m=>by obtain ⟨y,h,e⟩:=mm.mp m;exact hx (j y (.tail _ h) x (.head _) e▸h),a2 nx fun a ha b hb=>j a (.tail _ ha) b (.tail _ hb)⟩
theorem a1 {t} [BEq t] [LawfulBEq t] {U:L t} {a b:t} (d:U.Nodup) (e:a≠b):
  let r:=(U.erase a).erase b
  (b2 (U.contains a) a (b2 (U.contains b) b r)).Perm U/\a ∉ r/\b ∉ r/\r.Nodup:=by
 intro r
 have pe:∀ (V:L t) (x:t),(b2 (V.contains x) x (V.erase x)).Perm V:=fun V x=>by
  cases h:V.contains x
  · rw [show b2 false x (V.erase x)=V.erase x from rfl,erase_of_not_mem (by simp only [cm,decide_eq_false_iff_not] at h;exact h)]
  · exact (perm_cons_erase (by simp only [cm,decide_eq_true_eq] at h;exact h)).symm
 have p:(b2 (U.contains b) b r).Perm (U.erase a):=(show U.contains b=(U.erase a).contains b by simp only [cm,mem_erase_of_ne e.symm])▸pe (U.erase a) b
 exact ⟨(by cases U.contains a;exact p;exact .cons a p:(b2 _ a _).Perm _).trans (pe U a),fun h=>d.not_mem_erase (mem_of_mem_erase h),(d.erase a).not_mem_erase,(d.erase a).erase b⟩
theorem b4 {d:Nat} (h:d<4):d=0\/d=1\/d=2\/d=3:=by omega
theorem b5 {d:Nat} (h:d<4) (a b:a3):a8 d a b=a8 (b1 d) b a:=by rcases b4 h with rfl | rfl | rfl | rfl<;>simp only [a8,b1,Nat.reduceEqDiff,if_,it_,BitVec.and_comm,BitVec.or_comm]
def b3 (T:a3):Nat->L a3->Prop
 | 0,S=>S.Perm [T]/\a9 T
 | k+1,S=>∃ (a b:a3) (r:L a3) (d:Nat) (ja jb:B),d<4/\(a::b::r).Perm S/\a9 a/\a9 b/\a≠b/\a8 d a b ∉ S/\a ∉ r/\b ∉ r/\r.Nodup/\b3 T k (a8 d a b::b2 ja a (b2 jb b r))
theorem b7 {T k S S'} (p:S.Perm S') (h:b3 T k S):b3 T k S':=by
 cases k with | zero=>exact ⟨p.symm.trans h.1,h.2⟩ | succ=>obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,f,x,y,n,tl⟩:=h;exact ⟨a,b,r,d,u,v,hd,hp.trans p,ha,hb,e,fun m=>f (p.mem_iff.mpr m),x,y,n,tl⟩
theorem b8 {T k S} (h:b3 T k S):S.Nodup:=by
 cases k with | zero=>exact h.1.nodup_iff.mpr (nc.mpr ⟨not_mem_nil,.nil⟩) | succ=>obtain ⟨_,_,_,_,_,_,_,p,_,_,e,_,x,y,n,_⟩:=h;exact p.nodup_iff.mp (nc.mpr ⟨fun m=>(mc.mp m).elim e x,nc.mpr ⟨y,n⟩⟩)
theorem h6 {t} {k:B} {x a:t} {xs} (h:x ∈ b2 k a xs):x=a\/x ∈ xs:=by cases k;exact .inr h;exact mc.mp h
theorem b9 {T k S} (h:b3 T k S):∀ x ∈ S,a9 x:=by
 induction k generalizing S with
 | zero=>intro x hx;rw [ms.mp (h.1.mem_iff.mp hx)];exact h.2
 | succ _ ih=>
  obtain ⟨_,_,_,_,u,v,_,p,ha,hb,_,_,_,_,_,tl⟩:=h;intro x hx
  rcases mc.mp (p.mem_iff.mpr hx) with rfl | hx;exact ha;rcases mc.mp hx with rfl | hx;exact hb
  exact ih tl x (.tail _ (by cases u<;>cases v<;>first | exact hx | exact .tail _ hx | exact .tail _ (.tail _ hx)))
theorem c0 {T k S} (h:b3 T k S):S.length<=k+1:=by
 induction k generalizing S with
 | zero=>rw [h.1.length_eq];exact Nat.le_refl 1
 | succ _ ih=>obtain ⟨_,_,_,_,u,v,_,p,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;have h2:=p.length_eq;cases u<;>cases v<;>simp only [b2,bf,if_,it_,lc] at h1 h2 ⊢<;>omega
def c1 (i:a4) (a:a3):B:=a.getLsbD i.val
theorem c2 (i):c1 i a5=false:=bz _
theorem c3 (i):c1 i a6=true:=by simp only [c1,a6,BitVec.getLsbD_allOnes,i.isLt,dt]
theorem c4 (i) (a:a3):c1 i (a7 a)= !(c1 i a):=by simp only [c1,a7,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c5 (i d) (a b:a3):c1 i (a8 d a b)=(if d=0 then c1 i a&&c1 i b else if d=1 then c1 i a||c1 i b else if d=2 then c1 i a&& !(c1 i b) else !(c1 i a)&&c1 i b):=by
 unfold a8;split;exact BitVec.getLsbD_and ..;split;exact BitVec.getLsbD_or ..;split<;>simp only [c1,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c6 {a b:a3} (h:∀ i,c1 i a=c1 i b):a=b:=BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def c7 (a:a3):a3:=if c1 0 a then a7 a else a
theorem d1 (a:a3):c7 (a7 a)=c7 a:=by cases h:c1 0 a<;>simp only [c7,c4,h,bnf,bnt,bf,it_,if_];exact BitVec.not_not
def d4 (d:B) (a b:a3):=if d then a|||b else a&&&b
theorem d5 (i) (d:B) (a b:a3):c1 i (d4 d a b)=(if d then c1 i a||c1 i b else c1 i a&&c1 i b):=by cases d;exact BitVec.getLsbD_and ..;exact BitVec.getLsbD_or ..
def d7 (w:L a3) (g:Gate):a3:=let xs:=g.inputs.map (w.getD · a5);match g.op with | .and=>xs.foldr (d4 false) a6 | .or=>xs.foldr (d4 true) a5 | .not=>a7 (xs.headD a5) | _=>a5
def d8:L Gate->L a3->L a3 | [],w=>w | g::gs,w=>d8 gs (w++[d7 w g])
def d9 (w:L a3) (v:a3):Prop:=v ∈ w\/¬a9 v
def e0 (w:L a3) (v:a3):Prop:=d9 w (c7 v)
def e1 (w:L a3) (z:a3):Prop:=∃ d a b,d<4/\a ∈ w/\b ∈ w/\a9 a/\a9 b/\a≠b/\z=a8 d a b
theorem e5 {w a b} (d:B) (ha:e0 w a) (hb:e0 w b):e0 w (d4 d a b)\/e1 w (c7 (d4 d a b)):=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\c7 (d4 d a b)=a8 e (c7 a) (c7 b):=⟨if d then (if c1 0 a then (if c1 0 b then 0 else 2) else (if c1 0 b then 3 else 1)) else (if c1 0 a then (if c1 0 b then 1 else 3) else (if c1 0 b then 2 else 0)),by cases d<;>cases c1 0 a<;>cases c1 0 b<;>decide,c6 fun i=>by cases d<;>cases h1:c1 0 a<;>cases h2:c1 0 b<;>simp only [c7,d5,h1,h2,c5,c4,bat,baf,bof,Bool.or_true,bf,it_,if_]<;>cases c1 i a<;>cases c1 i b<;>rfl⟩
 unfold e0 at ha hb ⊢;rw [eq]
 have n1:∀ x,c7 x≠a6:=fun x h=>by have h0:c1 0 (c7 x)=false:=(by cases h1:c1 0 x<;>simp only [c7,h1,bf,if_,it_,c4,bnt]);rw [h,c3] at h0;cases h0
 have x1:=n1 a;have y1:=n1 b;generalize c7 a=x at ha x1 ⊢;generalize c7 b=y at hb y1 ⊢
 have rz:d9 w a5:=.inr (·.1 rfl)
 have mk:∀ z,(∀ i,c1 i (a8 e x y)=c1 i z)->d9 w z->d9 w (a8 e x y):=fun z h u=>(c6 h).symm▸u
 by_cases h:x=y
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk x (fun i=>?_) ha;rw [c5];cases c1 i x<;>decide) | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide)
 by_cases x0:x=a5
 · subst x;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i y<;>decide) | (refine mk y (fun i=>?_) hb;rw [c5,c2];cases c1 i y<;>decide)
 by_cases y0:y=a5
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide) | (refine mk x (fun i=>?_) ha;rw [c5,c2];cases c1 i x<;>decide)
 exact .inr ⟨e,x,y,he,ha.resolve_right (· ⟨x0,x1⟩),hb.resolve_right (· ⟨y0,y1⟩),⟨x0,x1⟩,⟨y0,y1⟩,h,rfl⟩
theorem e6 {w} {v:a3} (h:v=a5\/v=a6):e0 w v:=.inr fun p=>by rcases h with rfl | rfl<;>exact p.1 (by decide)
def e8 (g:Gate):B:=match g.op with | .not=>true | _=>false
theorem f0 {T} {w:L a3} {z:a3} {k S c} (h:b3 T k S) (hz:d9 w z\/(c=1/\e1 w z)) (u:∀ a ∈ S,a ∈ w++[z]):∃ k' S',k'<=k+c/\b3 T k' S'/\∀ a ∈ S',a ∈ w:=by
 by_cases m:z ∈ S
 · by_cases hw:z ∈ w
   · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).elim id (ms.mp ·▸hw)⟩
   · rcases hz with r | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,e,rfl⟩
     · exact False.elim ((r.resolve_left hw) (b9 h z m))
     · let U:=S.erase (a8 d a b);have n:=b8 h
       have hU:∀ v ∈ U,v ∈ w:=fun v hv=>(ma.mp (u v (mem_of_mem_erase hv))).resolve_right fun q=>n.not_mem_erase (ms.mp q▸hv)
       obtain ⟨p1,r1,r2,nr⟩:=a1 (n.erase _) e
       have rw':∀ v ∈ (U.erase a).erase b,v ∈ w:=fun v hv=>hU v (mem_of_mem_erase (mem_of_mem_erase hv))
       exact ⟨k+1,a::b::_,Nat.le_refl _,⟨a,b,_,d,_,_,hd,.refl _,pa,pb,e,fun q=>by rcases mc.mp q with j | q;exact hw (j.symm▸ha);rcases mc.mp q with j | q;exact hw (j.symm▸hb);exact hw (rw' _ q),r1,r2,nr,b7 ((perm_cons_erase m).trans (.cons _ p1.symm)) h⟩,fun v hv=>by rcases mc.mp hv with rfl | hv;exact ha;rcases mc.mp hv with rfl | hv;exact hb;exact rw' v hv⟩
 · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).resolve_right fun q=>m (ms.mp q▸ha)⟩
theorem f2 (i) (w:L a3) (j:Nat):(w.map (c1 i)).getD j false=c1 i (w.getD j a5):=by rw [gd,gd,getElem?_map];cases w[j]? with | none=>exact (c2 _).symm | some _=>rfl
theorem f4 (gs:L Gate) (i) (w:L a3) (hg:∀ g ∈ gs,G3 g):
  (d8 gs w).map (c1 i)=gs.foldl (fun (l:L B) g=>l++[g.op.eval (g.inputs.map (l.getD · false))]) (w.map (c1 i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  have rb:c1 i (d7 w g)=g.op.eval (g.inputs.map ((w.map (c1 i)).getD · false)):=by
   obtain ⟨o,l⟩:=g;have h:=hg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at h;simp only [d7,f2]
   rcases h with rfl | rfl | rfl
   · clear ih hg;induction l with | nil=>exact c3 _ | cons a l h=>change c1 i (d4 false _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)&&·) h
   · clear ih hg;induction l with | nil=>exact c2 _ | cons a l h=>change c1 i (d4 true _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)||·) h
   · cases l with | nil=>change c1 i (a7 a5)= !false;rw [c4,c2] | cons=>exact c4 _ _
  change (d8 gs (w++[d7 w g])).map _ =_;rw [ih _ fun a ha=>hg a (.tail _ ha)];simp only [foldl_cons,map_append,map_singleton,rb]
abbrev f5 (R:Type):=R->B
def f6 {R} (a:f5 R):f5 R:=(!a ·)
def f7 {R} (o:B) (a b:f5 R):f5 R:=if o then fun r=>a r||b r else fun r=>a r&&b r
def f8 {R} (d:Nat) (a b:f5 R):f5 R:=if d=0 then f7 false a b else if d=1 then f7 true a b else if d=2 then f7 false a (f6 b) else f7 false (f6 a) b
def f9 {R} (a:f5 R):Prop:=∃ b:B,a=fun _=>b
noncomputable def g0 {R} (a:f5 R):Nat:=@ite _ (f9 a) (Classical.propDecidable _) 1 0
noncomputable def g1 {R} (xs:L (f5 R)):Nat:=(xs.map g0).sum
def g2 {R} (p:L (f5 R)) (v:f5 R):Prop:=v ∈ p\/f9 v\/f6 v ∈ p
def g4 {R} (r:L (f5 R)):Nat->L (f5 R)->Prop
 | 0,b=>b=r
 | p+1,c=>∃ (o:B) (bk:L (f5 R)) (a b:f5 R),g4 r p bk/\g2 bk a/\g2 bk b/\c=f7 o a b::bk
def g5 {R} (g:f5 R):Nat->L (f5 R)->Prop
 | 0,z=>Perm [g] z
 | s+1,z=>∃ (o:Nat) (u v:B) (a b:f5 R) (r:L (f5 R)),o<4/\(a::b::r).Perm z/\g5 g s (f8 o a b::b2 u a (b2 v b r))
theorem g9 {R} (a:f5 R):f6 (f6 a)=a:=funext fun r=>Bool.not_not (a r)
theorem h1 {R} {bk:L (f5 R)} {a} (h:g2 bk a):g2 bk (f6 a):=by rcases h with h | ⟨v,rfl⟩ | h;exact .inr (.inr ((g9 a).symm▸h));exact .inr (.inl ⟨!v,rfl⟩);exact .inl h
theorem h3 {R} {bk v} (w:f5 R) (h:g2 bk v):g2 (w::bk) v:=h.imp (.tail _) (Or.imp id (.tail _))
theorem h5 {R} {bk:L (f5 R)} {d a b} (hd:d<4) (ha:g2 bk a) (hb:g2 bk b):∃ o x y,f8 d a b=f7 o x y/\g2 bk x/\g2 bk y/\g0 x=g0 a/\g0 y=g0 b:=by
 have ci:∀ z:f5 R,g0 (f6 z)=g0 z:=fun z=>by
  have e:f9 (f6 z)↔f9 z:=⟨fun ⟨v,hv⟩=>⟨!v,g9 z▸congrArg f6 hv⟩,fun ⟨v,hv⟩=>⟨!v,hv▸rfl⟩⟩
  unfold g0;by_cases h:f9 z;simp only [h,e.mpr h,it_];simp only [h,show ¬f9 (f6 z) from (h <| e.mp ·),if_]
 rcases b4 hd with rfl | rfl | rfl | rfl
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,f6 b,rfl,ha,h1 hb,rfl,ci b⟩
 · exact ⟨false,f6 a,b,rfl,h1 ha,hb,ci a,rfl⟩
theorem h7 {R} {g:f5 R} (c:¬f9 g) {s ws} (h:g5 g s ws) (rt:L (f5 R)) {p bk} (hp:g4 rt p bk) (hs:∀ a ∈ ws,g2 bk a):
  ∃ q n,g4 rt q n/\g2 n g/\q+g1 ws<=p+s:=by
 induction s generalizing ws p bk with
 | zero=>refine ⟨p,bk,hp,hs g (h.mem_iff.mp (.head _)),?_⟩;unfold g1;rw [a0s (h.symm.map g0)];simp only [mp,map_nil,sum_cons,sum_nil,g0,c,if_];omega
 | succ s ih=>
  obtain ⟨op,u,v,a,b,r,hd,pm,tl⟩:=h
  have s':∀ w ∈ a::b::r,g2 bk w:=fun w hw=>hs w (pm.mem_iff.mp hw)
  obtain ⟨o,x,y,eq,hx,hy,cx,cy⟩:=h5 hd (s' a (.head _)) (s' b (.tail _ (.head _)))
  have ext:∃ q0 b0,g4 rt q0 b0/\g2 b0 (f7 o x y)/\(∀ w,g2 bk w->g2 b0 w)/\q0+g0 x+g0 y<=p+1+g0 (f7 o x y):=by
   by_cases cc:f9 x\/f9 y
   · refine ⟨p,bk,hp,?_,fun _ h=>h,?_⟩
     · have fc:∀ (o w:B) (z:f5 R),g2 bk z->g2 bk (f7 o (fun _=>w) z):=fun o w z hz=>by cases o<;>cases w;exact .inr (.inl ⟨false,rfl⟩);exact (show f7 false (fun _=>true) z=z from funext fun _=>bta _).symm▸hz;exact (show f7 true (fun _=>false) z=z from funext fun _=>bfo _).symm▸hz;exact .inr (.inl ⟨true,rfl⟩)
       rcases cc with ⟨w,rfl⟩ | ⟨w,rfl⟩;exact fc o w y hy;rw [show f7 o x _ =f7 o (fun _=>w) x from funext fun t=>by cases o;exact Bool.and_comm ..;exact Bool.or_comm ..];exact fc o w x hx
     · have bc:f9 x->f9 y->f9 (f7 o x y):=fun ⟨_,e1⟩ ⟨_,e2⟩=>by subst e1 e2;cases o<;>exact ⟨_,rfl⟩
       by_cases ca:f9 x<;>by_cases cb:f9 y<;>simp only [g0,ca,cb,it_,if_]<;>first | (simp only [bc ca cb,it_];omega) | omega | exact False.elim (cc.elim ca cb)
   · exact ⟨p+1,_,⟨o,bk,x,y,hp,hx,hy,rfl⟩,.inl (.head _),fun _=>h3 _,by simp only [g0,show ¬f9 x from (cc <| .inl ·),show ¬f9 y from (cc <| .inr ·),if_];omega⟩
  obtain ⟨q0,b0,hq0,hz,inc,le0⟩:=ext;rw [<-eq] at hz le0;rw [cx,cy] at le0
  obtain ⟨q,W,hW,hv,hl⟩:=ih tl hq0 fun w hw=>by rcases mc.mp hw with rfl | hh;exact hz;apply inc;apply s';rcases h6 hh with rfl | hh;exact .head _;exact .tail _ (mc.mpr (h6 hh))
  have he:g1 ws=g0 a+(g0 b+g1 r):=a0s (pm.symm.map g0)
  have mk:∀ (z:f5 R) xs k,g1 xs<=g1 (b2 k z xs):=fun _ _ k=>by cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
  have:=mk a (b2 v b r) u;have:=mk b r v
  change q+(g0 (f8 op a b)+g1 (b2 u a (b2 v b r)))<=q0+s at hl;exact ⟨q,W,hW,hv,by omega⟩
def h8 (a:a3):f5 a4:=(c1 · a)
def h9 (f:f5 a4):a3:=(BitVec.ofBoolListLE (ofFn f)).cast length_ofFn
theorem j0 (f:f5 a4) (r:a4):c1 r (h9 f)=f r:=by simp only [c1,h9,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,gd,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem j1 (v:a3):h9 (h8 v)=v:=c6 (j0 (h8 v))
theorem j4 (d:Nat) (a b:a3):h8 (a8 d a b)=f8 d (h8 a) (h8 b):=funext fun r=>by simp only [h8,c5,f8];split;rfl;split;rfl;split<;>rfl
theorem j5 {t u} (f:t->u) (d:B) (a:t) (l:L t):(b2 d a l).map f=b2 d (f a) (l.map f):=by cases d<;>rfl
theorem j6 {t} (k:B) (a:t) (l:L t) (n:l.Nodup) (h:a ∉ l):(b2 k a l).Nodup:=by cases k;exact n;exact nc.mpr ⟨h,n⟩
theorem j7 {T:a3} {k S} (h:b3 T k S):g5 (h8 T) k (S.map h8):=by
 induction k generalizing S with
 | zero=>exact h.1.symm.map h8
 | succ _ ih=>obtain ⟨a,b,r,d,u,v,hd,hp,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,j4] at h1;exact ⟨d,u,v,h8 a,h8 b,r.map h8,hd,hp.map h8,h1⟩
theorem k0 {bk:L (f5 a4)} {a} (h:g2 bk a):e0 ((bk.map h9).map c7) (h9 a):=by
 rcases h with m | ⟨b,rfl⟩ | m
 · exact .inl (m3m (m3m m))
 · exact e6 (by cases b;exact .inl (c6 fun i=>(j0 _ i).trans (c2 i).symm);exact .inr (c6 fun i=>(j0 _ i).trans (c3 i).symm))
 · exact .inl (by rw [<-d1,<-show h9 (f6 a)=a7 (h9 a) from c6 fun r=>by rw [j0,c4,j0];rfl];exact m3m (m3m m))
def k2 (a:a3):B:= !(c1 0 a)
theorem k3 {w:L a3} (h:w.all k2=true):w.map c7=w:=
 (map_congr_left fun a ha=>by have hw:=ae.mp h a ha;simp only [k2,bn] at hw;simp only [c7,hw,bf,if_];rfl).trans (map_id w)
theorem k5 {T k S} (h:b3 T k S) {r s:a4} (df:c1 r T≠c1 s T):∃ a ∈ S,c1 r a≠c1 s a:=by
 induction k generalizing S with
 | zero=>exact ⟨T,h.1.mem_iff.mpr (.head _),df⟩
 | succ _ ih=>
  obtain ⟨a,b,_,_,_,_,_,hp,_,_,_,_,_,_,_,tl⟩:=h;obtain ⟨v,hv,hd⟩:=ih tl
  rcases mc.mp hv with rfl | hu
  · by_cases e:c1 r a=c1 s a;exact ⟨b,hp.mem_iff.mp (.tail _ (.head _)),fun q=>hd (by rw [c5,c5,e,q])⟩;exact ⟨a,hp.mem_iff.mp (.head _),e⟩
  · refine ⟨v,hp.mem_iff.mp ?_,hd⟩;rcases h6 hu with rfl | hu;exact .head _;rcases h6 hu with rfl | hu;exact .tail _ (.head _);exact .tail _ (.tail _ hu)
def k8 (rt:L a3) (T:a3) (L:Nat):Prop:=∀ p bk,g4 (rt.map h8) p bk->g2 bk (h8 T)->L<=p
def k9 (T:a3) (c:Nat) (S:L a3):Prop:=∀ k,k<=c->¬b3 T k S
theorem m0 {T c S S'} (p:S.Perm S') (h:k9 T c S):k9 T c S':=fun k hk r=>h k hk (b7 p.symm r)
def m1 (T:a3) (rt:L a3) (a:a3):Prop:=∃ r s:a4,c1 r T≠c1 s T/\∀ v ∈ rt,v≠a->c1 r v=c1 s v
theorem m2 {rt T L} (hp:a9 T) (nT:k2 T=true) (nd:rt.Nodup) (nR:rt.all k2=true) (es:∀ a ∈ rt,m1 T rt a) (no:k9 T L rt):k8 rt T (L+1):=by
 intro p bk h ha
 have k1:∀ {p bk},g4 (rt.map h8) p bk->∀ {k S},b3 T k S->(∀ a ∈ S,a ∈ (bk.map h9).map c7)->∃ l V,l<=p+k/\b3 T l V/\∀ a ∈ V,a ∈ rt:=by
  intro p bk hp';induction p generalizing bk with
  | zero=>subst hp';intro k S r u;simp only [map_map,Function.comp_def,j1,map_id',k3 nR] at u;exact ⟨k,S,by omega,r,u⟩
  | succ p ih=>
   obtain ⟨d,b0,a,b,h0,ha',hb',rfl⟩:=hp';intro k S r u
   rw [mp,mp,show h9 (f7 d a b)=d4 d (h9 a) (h9 b) from c6 fun q=>by rw [j0,d5,j0,j0];cases d<;>rfl] at u
   obtain ⟨k',S',hk,r',s'⟩:=f0 (c:=1) r ((e5 d (k0 ha') (k0 hb')).imp id (⟨rfl,·⟩)) fun x m=>(mc.mp (u x m)).elim (fun e=>ma.mpr (.inr (ms.mpr e))) (ma.mpr <| .inl ·)
   obtain ⟨l,V,hl,hr,hs⟩:=ih h0 r' s';exact ⟨l,V,by omega,hr,hs⟩
 have hm:=k0 ha;rw [j1] at hm;unfold e0 at hm;rw [show c7 T=T by simp only [k2,bn] at nT;simp only [c7,nT,bf,if_]] at hm
 obtain ⟨k,S,hk,r,hs⟩:=k1 h (k:=0) (S:=[T]) ⟨.refl _,hp⟩ fun a ha=>ms.mp ha▸hm.resolve_right (· hp)
 have sub:∀ a ∈ rt,a ∈ S:=fun a ha=>by obtain ⟨x,y,hd,iso⟩:=es a ha;obtain ⟨v,hv,hdv⟩:=k5 r hd;by_cases e:v=a;exact e▸hv;exact False.elim (hdv (iso v (hs v hv) e))
 exact Nat.le_of_not_lt fun sm=>no k (by omega) (b7 (a0 nd (Nat.le_antisymm (a0l nd sub) (a0l (b8 r) hs)) sub).symm r)
theorem m3 {v:a3} (hv:a9 v):¬f9 (h8 v):=fun ⟨b,h⟩=>by cases b;exact hv.1 (c6 fun i=>(congrFun h i).trans (c2 i).symm);exact hv.2 (c6 fun i=>(congrFun h i).trans (c3 i).symm)
def m4 (a:Nat):a3:=BitVec.ofNat 64 a
def m5:Nat:=18446744073709551615
def m6 (w p:Nat):B:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem m7 (w p:Nat):m6 w p=w.testBit p:=by
 unfold m6;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
 show (w/2^p%2==1)=(w/2^p%2!=0);rcases m2o (w/2^p) with h | h<;>rw [h]<;>rfl
def m8 (w m:Nat):B:= !(Nat.beq (Nat.land w m) 0)
def m9:Nat->Nat | 0=>12297829382473034410 | 1=>14757395258967641292 | 2=>17361641481138401520 | 3=>18374966859414961920 | 4=>18446462603027742720 | _=>18446744069414584320
def n0 (o a b:Nat):Nat:=bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem n1 (r:a4) (a:Nat):c1 r (m4 a)=a.testBit r.val:=by simp only [c1,m4,BitVec.getLsbD_ofNat,r.isLt,dt,bta]
theorem n2 (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem n3 (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem n4 (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor ..
theorem n5 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by cases e:Nat.beq a b;rfl;exact absurd (be e) h
theorem n6 (w p:Nat):m8 w (Nat.pow 2 p)=w.testBit p:=by
 unfold m8;cases hw:w.testBit p
 · rw [show Nat.land w (Nat.pow 2 p)=0 from eqb fun i=>by rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,bz];by_cases hi:p=i;subst hi;rw [hw];rfl;simp only [hi,df,baf]];rfl
 · rw [n5 fun hz=>by have h:=congrArg (·.testBit p) hz;rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,bat,hw,bz] at h;cases h];rfl
theorem n7 (o a b:Nat):m4 (n0 o a b)=a8 o (m4 a) (m4 b):=c6 fun r=>by
 rw [c5,n1,n1,n1]
 by_cases h0:o=0;subst h0;exact Nat.testBit_and ..
 by_cases h1:o=1;subst h1;exact Nat.testBit_or ..
 by_cases h2:o=2
 · subst h2;change (Nat.xor a (Nat.land a b)).testBit r.val=_;rw [n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
 · unfold n0;rw [n5 h0,n5 h1,n5 h2];simp only [bcf,h0,h1,h2,if_,n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
theorem o0 {a b:Nat} (ha:a<2^64) (hb:b<2^64) (h:m4 a=m4 b):a=b:=by have:=congrArg BitVec.toNat h;simpa only [m4,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def o1 (R:LN):L a3:=R.map (m4 <| m9 ·)
def LowN (u:B) (R:LN) (T L:Nat):Prop:=u=true->k8 (o1 R) (m4 T) L
def baseOK (T:Nat) (R:LN) (E:L N3):B:=decide (T<2^64)&& !(T.testBit 0)&&(E.map Prod.fst==R)&& !R.isEmpty&&decide (o1 R).Nodup&&R.all (fun i=> !((m9 i).testBit 0))&&E.all (fun e=>decide (e.2.1<64)&&decide (e.2.2<64)&&(T.testBit e.2.1!=T.testBit e.2.2)&&R.all (fun i=>i==e.1||(m9 i).testBit e.2.1==(m9 i).testBit e.2.2))
theorem o3 {T R E} (h:baseOK T R E=true):T<2^64/\k2 (m4 T)=true/\(o1 R).Nodup/\(o1 R).all k2=true/\(∀ a ∈ o1 R,m1 (m4 T) (o1 R) a)/\a9 (m4 T):=by
 simp only [baseOK,ba,decide_eq_true_eq,bq,bn,ae] at h
 obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,ne⟩,nd⟩,pr⟩,he⟩:=h
 have es:∀ a ∈ o1 R,m1 (m4 T) (o1 R) a:=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;rw [<-hE] at hi;obtain ⟨e,m,rfl⟩:=mm.mp hi;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e m
  refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,fun eq=>by rw [n1,n1] at eq;simp only [eq,bne_self_eq_false,bf] at h3,fun v hv q=>?_⟩
  obtain ⟨j,hj,rfl⟩:=mm.mp hv;rw [n1,n1];have:=h4 j hj;simp only [bo,bq] at this;exact this.elim (fun h=>absurd (congrArg (m4 <| m9 ·) h) q) id
 refine ⟨hT,by have:c1 0 (m4 T)=false:=(n1 0 T).trans h0;simp only [k2,this,bnf],nd,ae.mpr fun a ha=>by obtain ⟨i,hi,rfl⟩:=mm.mp ha;have:c1 0 (m4 (m9 i))=false:=(n1 0 _).trans (pr i hi);simp only [k2,this,bnf],es,?_⟩
 cases R with | nil=>cases ne | cons i _=>obtain ⟨r,s,hd,_⟩:=es (m4 (m9 i)) (m3m (.head _));exact ⟨fun q=>hd (by rw [q,c2,c2]),fun q=>hd (by rw [q,c3,c3])⟩
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K+2<=R.length):LowN u R T (K+1):=fun _=>
 have b:=o3 hB;m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 fun k hk r=>by have:=c0 r;rw [o1,length_map] at this;omega
theorem o5:∀ (i:Fin 6) (q:a4),(m9 i.val).testBit q.val=q.val.testBit i.val:=by decide+kernel
def o8 (b:B):Nat:=bif b then 1 else 0
def o9 (r:LN) (a b z:Nat) (u v:B):L a3:=m4 z::b2 u (m4 a) (b2 v (m4 b) (r.map m4))
def p0 (z:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x z then true else p0 z xs
theorem p0_eq (z:Nat) (l:LN):p0 z l=l.any (Nat.beq · z):=by induction l with | nil=>rfl | cons x xs ih=>unfold p0;cases h:Nat.beq x z<;>simp only [List.any_cons,h,bcf,bct,Bool.false_or,Bool.true_or,ih]
def p1 (r:LN) (a b z:Nat) (u v:B):LN:=z::(bif u then a::(bif v then b::r else r) else bif v then b::r else r)
theorem p2 (r:LN) (a b z:Nat) (u v:B):(p1 r a b z u v).map m4=o9 r a b z u v:=by cases u<;>cases v<;>rfl
def p5:L t->Nat->Option t | [],_=>none | x::_,0=>some x | _::xs,n+1=>p5 xs n
theorem p6:∀ {l:L t} {n:Nat} {x:t},p5 l n=some x->x ∈ l | [],_,_,h=>by cases h | _::_,0,_,h=>by cases h;exact .head _ | _::_,_+1,_,h=>.tail _ (p6 h)
def p7:LN->B | []=>true | [x]=>Nat.blt x (2^64) | x::y::l=>Nat.blt x y&&p7 (y::l)
theorem p8 {l:LN} (h:p7 l=true):l.Pairwise (·<·)/\∀ x ∈ l,x<2^64:=by
 induction l with
 | nil=>exact ⟨.nil,fun _ h=>by cases h⟩
 | cons x l ih=>cases l with
  | nil=>simp only [p7,bl] at h;exact ⟨pairwise_cons.mpr ⟨fun _ m=>(by cases m),.nil⟩,fun v hv=>ms.mp hv▸h⟩
  | cons y l=>
   simp only [p7,ba,bl] at h;obtain ⟨i1,i2⟩:=ih h.2;have hy:=pairwise_cons.mp i1
   exact ⟨pairwise_cons.mpr ⟨fun v hv=>(mc.mp hv).elim (·▸h.1) (Nat.lt_trans h.1 <| hy.1 v ·),i1⟩,fun v hv=>(mc.mp hv).elim (·▸Nat.lt_trans h.1 (i2 y (.head _))) (i2 v)⟩
def LevelN (u:B) (T k:Nat) (Ws:L LN):Prop:=u=true->∀ s ∈ Ws,k9 (m4 T) k (s.map m4)
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1++D2):=fun hu s hs=>(ma.mp hs).elim (h1 hu s) (h2 hu s)
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W') (h:W'.contains (R.map m9)=true):LowN u R T (K+1):=fun hu=>by
 have b:=o3 hB;apply m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1
 simp only [cm,decide_eq_true_eq] at h;simpa only [o1,map_map,Function.comp_def] using hI hu (R.map m9) h
def q3 {R S:Type} (f:S->R) (a:f5 R):f5 S:=(a <| f ·)
theorem q5 {R S:Type} (f:S->R) {g s ws} (h:g5 g s ws) (nc:¬f9 (q3 f g)) {rt:L (f5 S)} {p bk L} (hp:g4 rt p bk) (hs:∀ a ∈ ws.map (q3 f),g2 bk a) (hl:∀ q bs,g4 rt q bs->g2 bs (q3 f g)->L<=q):
  L+g1 (ws.map (q3 f))<=p+s:=by
 have qr:∀ {s ws},g5 g s ws->g5 (q3 f g) s (ws.map (q3 f)):=by
  intro s;induction s with
  | zero=>intro _ h;exact h.map (q3 f)
  | succ _ ih=>
   intro _ ⟨o,u,v,a,b,r,hd,pm,tl⟩
   have h1:=ih tl;rw [mp,j5,j5,show q3 f (f8 o a b)=f8 o (q3 f a) (q3 f b) by unfold q3 f8;split;rfl;split;rfl;split<;>rfl] at h1
   exact ⟨o,u,v,q3 f a,q3 f b,r.map (q3 f),hd,pm.map (q3 f),h1⟩
 obtain ⟨q,bs,hq,ht,hle⟩:=h7 nc (qr h) rt hp hs;have:=hl q bs hq ht;omega
abbrev SliceD:=Nat×Nat×LN×B
def SliceProp (u:B) (R:LN) (T:Nat) (s:SliceD):Prop:=
 u=true->(∃ (f:a4->a4) (rt:L a3),(∀ r,c1 (f r) (m4 s.1)=true)/\(∀ a ∈ o1 R,g2 (rt.map h8) (q3 f (h8 a)))/\¬f9 (q3 f (h8 (m4 T)))/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->s.2.1<=p)/\∀ v ∈ s.2.2.1,v ∈ R
def q6:LN->B | []=>true | x::xs=> !(xs.contains x)&&q6 xs
def q8:LN->Nat->Nat->Nat | [],w,_=>w | v::vs,w,r=>q8 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r/2)
theorem q9 (v i:Nat) (b:B):(if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
 cases b;exact bz _;simp only [↓reduceIte,bta,show Nat.pow 2 v=2^v from rfl,Nat.testBit_two_pow];by_cases h:i=v;subst h;simp only [dt];simp only [h,Ne.symm h,df]
theorem r1 (vs:LN) (w r i:Nat) (hi:i ∉ vs):(q8 vs w r).testBit i=w.testBit i:=by
 induction vs generalizing w r with | nil=>rfl | cons v vs ih=>rw [q8,ih _ _ (hi <| .tail _ ·),n3,q9,decide_eq_false (fun h:i=v=>hi (h▸.head _)),baf,bof]
def r3 (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w:Nat) (fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8 vs w r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSlice {u R T E R' E' G d L vs w fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3 u R T R' G d vs w fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨_,w6⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r2:∀ (vs:LN) w r j (_ :j<vs.length),vs.Nodup->(∀ v ∈ vs,w.testBit v=false)->(q8 vs w r).testBit vs[j]=r.testBit j:=fun vs=>by
  induction vs with
  | nil=>intro _ _ _ hj;cases hj
  | cons v vs ih=>
   intro w r j hj nd hw;obtain ⟨vn,nd'⟩:=nc.mp nd;cases j with
   | zero=>
    have hm:Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by change (r%2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases m2o r with h | h<;>rw [h]<;>rfl
    simp only [q8,getElem_cons_zero];rw [r1 vs _ _ v vn,n3,q9,hw v (.head _),hm,decide_eq_true rfl,bat,bfo]
   | succ j=>
    simp only [q8,getElem_cons_succ];rw [ih _ (r/2) j (Nat.lt_of_succ_lt_succ hj) nd' fun x hx=>by rw [n3,q9,hw x (.tail _ hx),decide_eq_false fun h:x=v=>vn (h▸hx),baf,bof]]
    rw [<-Nat.pow_one 2,<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
 let f:a4->a4:=fun r=>⟨q8 vs w r.val,r0 vs w r.val w6 fun v hv=>R6 v (hvs v hv).1⟩
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases iv:i ∈ vs
  · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
    rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
    exact .inl (m3m (m3m jR))
  · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r)];exact r1 vs w r.val i iv⟩)
 have obs:q3 f (h8 (m4 T))=if fl then f6 (h8 (m4 G)) else h8 (m4 G):=funext fun r=>by
  have q:=(hr r.val r.isLt).2;change c1 (f r) (m4 T)=_;rw [n1];cases fl<;>simp only [Bool.xor_false,Bool.xor_true,bf,it_,if_] at q ⊢;exact q.trans (n1 r G).symm;change _ = !(c1 r (m4 G));rw [n1,<-q,Bool.not_not]
 refine ⟨⟨f,o1 R',fun r=>(n1 (f r) d).trans (hr r.val r.isLt).1,hav,?_,?_⟩,fun v hv=>(hvs v hv).1⟩
 · rw [obs];cases fl;exact m3 b'.2.2.2.2.2;exact fun ⟨v,hv⟩=>m3 b'.2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
 · rw [obs];cases fl;exact hL hu;exact fun p bk hrp ha=>hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)
def u3 (d v:Nat):B:=let m:=Nat.land v d;Nat.beq m 0||Nat.beq m d
def r5 (d v:Nat):Nat:=bif u3 d v then 1 else 0
def r6 (d:Nat):LN->Nat | []=>0 | v::l=>Nat.add (r5 d v) (r6 d l)
def r7 (u:B) (P:LN):L N3->LN | []=>P | c::cs=>r7 u (bif (u||Nat.blt c.1 2) then P++[n0 c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def r8 (d:Nat) (vs:LN):LN:=vs.map fun v=>Nat.land (m9 v) d
abbrev r9 (f:a4->a4) (v:Nat):f5 a4:=q3 f (h8 (m4 v))
def t0 (f:a4->a4) (bk:L (f5 a4)) (P:LN):Prop:=∀ v ∈ P,g2 bk (r9 f v)
theorem t1 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r9 f (Nat.land v d)=r9 f v:=funext fun r=>by have h:=dm r;rw [n1] at h;unfold r9 q3 h8;rw [n1,n1,n2,h,bat]
theorem t5 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r5 d v<=g0 (r9 f v):=by
 unfold r5;cases h:u3 d v;exact Nat.zero_le _
 have c:f9 (r9 f v):=by rw [<-t1 dm v];unfold u3 at h;rw [bo] at h;rcases h with h | h;exact ⟨false,funext fun r=>by rw [be h];exact (n1 (f r) 0).trans (bz _)⟩;exact ⟨true,funext fun r=>by rw [be h];exact dm r⟩
 simp only [g0,c,↓reduceIte];exact Nat.le_refl 1
theorem t7 {f:a4->a4} {rt bk p P} (o a b:Nat) (hr:g4 rt p bk) (hP:t0 f bk P) (ha:g2 bk (r9 f a)) (hb:g2 bk (r9 f b)):
  ∃ nxt,g4 rt (p+1) nxt/\t0 f nxt P/\g2 nxt (r9 f (n0 o a b))/\∀ v,g2 bk v->g2 nxt v:=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\∀ x y,a8 o x y=a8 e x y:=if h:o<4 then ⟨o,h,fun _ _=>rfl⟩ else ⟨3,by decide,fun x y=>by simp only [a8,show o≠0 by omega,show o≠1 by omega,show o≠2 by omega,Nat.reduceEqDiff,if_]⟩
 have hn:r9 f (n0 o a b)=f8 e (r9 f a) (r9 f b):=by unfold r9;rw [n7,eq,j4];unfold q3 f8;split;rfl;split;rfl;split<;>rfl
 obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=h5 he ha hb
 exact ⟨_,⟨op,bk,x,y,hr,hx,hy,rfl⟩,fun v hv=>h3 _ (hP v hv),by rw [hn,e1];exact .inl (.head _),fun _=>h3 _⟩
abbrev u0:=Nat×Nat×Nat×LN
def u1 (d:Nat) (P:LN) (m:Nat):B:=let dm:=Nat.xor d m;P.any fun x=>Nat.beq x m||Nat.beq x dm
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B) (c:u0):B:=
 match u2 c.1 c.2.2.2 r 0 with
 | none=>false
 | some s0=>
  let ma:=Nat.land a c.1;let ca:=Nat.beq ma 0||Nat.beq ma c.1
  if u&& !(ca||u1 c.1 c.2.2.2 ma) then false else
  let mb:=Nat.land b c.1;let cb:=Nat.beq mb 0||Nat.beq mb c.1
  if v&& !(cb||u1 c.1 c.2.2.2 mb) then false else
  let mz:=Nat.land z c.1;let cz:=Nat.beq mz 0||Nat.beq mz c.1
  let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
  if cz||u1 c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s)
  else (ca||u1 c.1 c.2.2.2 ma)&&(cb||u1 c.1 c.2.2.2 mb)&&Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,u1,bo,an] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | ⟨x,hx,h | h⟩
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · exact be h▸hP' x hx
  · have e:=hP' x hx;rw [be h,show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
 have u5:∀ (l:LN) acc s0,u2 d P l acc=some s0->(∀ w ∈ l,g2 bk (r9 f w))/\acc+r6 d l=s0:=fun l=>by
  induction l with
  | nil=>intro _ _ h;simp only [u2,Option.some.injEq] at h;exact ⟨fun _ hv=>(by cases hv),by dsimp only [r6];omega⟩
  | cons w ws ih=>
   intro acc s0 h;unfold u2 at h;dsimp only at h
   cases hc:u3 d w
   · have c':=hc;unfold u3 at c';simp only [c',bf,↓reduceIte] at h
     cases ha:u1 d P (Nat.land w d);simp only [ha,bf,↓reduceIte] at h;cases h
     simp only [ha,↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih acc s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [ha,Bool.or_true])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simpa only [bcf,Nat.add_eq,Nat.zero_add] using i2⟩
   · have c':=hc;unfold u3 at c';simp only [c',↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih (Nat.add acc 1) s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [hc,Bool.true_or])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simp only [bct,Nat.add_eq] at i2 ⊢;omega⟩
 have hk:∀ (p c' u':B) {m:B},(if p&& !(c'||u') then false else m)=true->(p=true->(c'||u')=true)/\m=true:=fun p c' u' {m} h=>by
  cases p;exact ⟨fun h=>(by cases h),h⟩;cases hu:c'||u';simp only [hu,bnf,bta,↓reduceIte] at h;cases h;simp only [hu,bnt,baf,bf,↓reduceIte] at h;exact ⟨fun _=>rfl,h⟩
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h;obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP a') (av hP b')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at lt;unfold u3 at hs;rwa [hs] at lt⟩
   · have z':=hz;unfold u3 at z';simp only [z',↓reduceIte,bl] at h
     exact ⟨_,bk,hr,hP,av hP hz,fun _ h=>h,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
  obtain ⟨q,b',r1,r2,r3,adv,r4⟩:=key;intro k' hkl run
  have km:((o9 r a b (n0 o a b) u v).map h8).map (q3 f)=r9 f (n0 o a b)::b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f))):=by simp only [o9,mp,j5,map_map,Function.comp_def,r9]
  have sp:∀ w ∈ ((o9 r a b (n0 o a b) u v).map h8).map (q3 f),g2 b' w:=by
   rw [km];intro w hw;rcases mc.mp hw with rfl | hw;exact r3
   have m2:∀ {c:B} {x:f5 a4} {l},w ∈ b2 c x l->(c=true/\w=x)\/w ∈ l:=fun {c}=>by cases c;exact .inr;exact fun h=>(mc.mp h).imp (⟨rfl,·⟩) id
   rcases m2 hw with ⟨hu,rfl⟩ | hw;exact av r2 (hka hu)
   rcases m2 hw with ⟨hv,rfl⟩ | hw;exact av r2 (hkb hv)
   obtain ⟨x,hx,rfl⟩:=mm.mp hw;exact adv _ (h1 x hx)
  have bd:=q5 f (j7 run) nc r1 sp lo;rw [km] at bd
  change cL+(g0 (r9 f (n0 o a b))+g1 (b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f)))))<=q+k' at bd
  have mk:∀ kp a (l:L (f5 a4)),(bif kp then r5 d a else 0)+g1 l<=g1 (b2 kp (r9 f a) l):=fun kp a l=>by cases kp;simp only [b2,bcf,bf,if_,Nat.zero_add,Nat.le_refl];exact Nat.add_le_add_right (t5 dm a) _
  have m3:∀ l:LN,r6 d l<=g1 (l.map (r9 f)):=fun l=>by induction l with | nil=>exact Nat.le_refl 0 | cons w _ ih=>rw [mp];exact Nat.add_le_add (t5 dm w) ih
  have:=mk u a (b2 v (r9 f b) (r.map (r9 f)));have:=mk v b (r.map (r9 f));have:=m3 r;have:=t5 dm (n0 o a b);omega
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,r7 u (r8 s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z:L SliceD} {C:L (Nat×L N3)} (hZ:∀ s ∈ Z,SliceProp u R T s) (hC:C.all (Nat.blt ·.1 Z.length)=true):u=true->∀ c ∈ C.map (mkCut u Z),u9 R T c:=fun hu c hc=>by
 subst hu;obtain ⟨q,hq,rfl⟩:=mm.mp hc
 have hi:q.1<Z.length:=by simpa only [bl] using ae.mp hC q hq
 have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by rw [gd,getElem?_eq_getElem hi];exact getElem_mem hi
 obtain ⟨⟨f,rt,dm,bs,nc,lo⟩,hv⟩:=hZ _ hm rfl
 have t9:∀ (cs:L N3) {bk p P},g4 (rt.map h8) p bk->t0 f bk P->∃ n,g4 (rt.map h8) (p+cs.length) n/\t0 f n (r7 true P cs):=fun cs=>by
  induction cs with
  | nil=>exact fun hr hP=>⟨_,hr,hP⟩
  | cons c cs ih=>
   intro bk p P hr hP
   have gd0:∀ i,g2 bk (r9 f (P.getD i 0)):=fun i=>by rw [gd];cases h:P[i]? with | none=>exact .inr (.inl ⟨false,funext fun r=>(n1 (f r) 0).trans (bz _)⟩) | some a=>exact hP a (mem_of_getElem? h)
   obtain ⟨n,h1,h2,h3,_⟩:=t7 c.1 _ _ hr hP (gd0 c.2.1) (gd0 c.2.2)
   obtain ⟨o,o1,o2⟩:=ih h1 fun v hv=>(ma.mp hv).elim (h2 v) (ms.mp ·▸h3)
   exact ⟨o,by rw [lc,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
 have g0':g4 (rt.map h8) 0 (rt.map h8):=rfl
 obtain ⟨bk,b1,b2⟩:=t9 q.2 g0' fun v hv'=>by obtain ⟨j,hj,rfl⟩:=mm.mp hv';rw [t1 dm];exact bs _ (m3m (hv j hj))
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def ofL:LN->Nat | []=>0 | x::xs=>Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem z1 {v i:Nat} (h:v<2^i):v.testBit i=false:=by rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h];rfl
theorem z3:∀ i a b,(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i&& !(b.testBit i)):=fun i=>by
 have hm:∀ a b,(a&&&b)%2=a%2*(b%2):=fun a b=>by have t:=Nat.testBit_and a b 0;simp only [Nat.testBit_zero] at t;rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rcases m2o (a&&&b) with h3 | h3<;>rw [h1,h2,h3] at t ⊢<;>first | rfl | cases t
 induction i with
 | zero=>intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b;change (a - (a&&&b)).testBit 0=_;simp only [Nat.testBit_zero];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m ⊢<;>have:(a - (a&&&b))%2=a%2 - (a&&&b)%2:=(by omega)<;>rw [this,h1,m]<;>decide
 | succ i ih=>
  intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b
  have hd:(a&&&b)/2=a/2&&&b/2:=by simpa only [Nat.pow_one] using @Nat.and_div_two_pow a b 1
  have hs:(a - (a&&&b))/2=a/2 - (a/2&&&b/2):=by rw [<-hd];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m<;>omega
  change (a - (a&&&b)).testBit (i+1)=_;rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,hs];exact ih (a/2) (b/2)
def z7 (N:Nat):Nat->Nat | 0=>0 | m+1=>Nat.add 1 (Nat.mul (z7 N m) (Nat.pow 2 N))
theorem z8 (N:Nat):∀ m x,x<2^N->Nat.mul x (z7 N m)<2^(m*N)
 | 0,_,_=>by simp only [z7,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
 | m+1,x,hx=>by
  have ih:=z8 N m x hx;change x*z7 N m<_ at ih;change x*(1+z7 N m*2^N)<2^((m+1)*N)
  rw [Nat.mul_add,Nat.mul_one,<-Nat.mul_assoc,Nat.succ_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul,Nat.add_comm];exact Nat.add_lt_add_left hx _) (Nat.mul_le_mul_right _ ih)
theorem z9 (N:Nat):∀ m x,x<2^N->∀ i j,i<m->j<N->(Nat.mul x (z7 N m)).testBit (i*N+j)=x.testBit j
 | 0,_,_,_,_,hi,_=>by omega
 | m+1,x,hx,i,j,hi,hj=>by
  rw [show Nat.mul x (z7 N (m+1))=2^N*Nat.mul x (z7 N m)+x by change x*(1+z7 N m*2^N)=_;rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,<-Nat.mul_assoc,Nat.mul_comm _ (2^N)];rfl,Nat.testBit_two_pow_mul_add _ hx]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,it_]
  | succ i'=>have h0:¬(Nat.succ i'*N+j<N):=(by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega);simp only [h0,↓reduceIte];rw [Nat.succ_mul,show i'*N+N+j - N=i'*N+j by omega];exact z9 N m x hx i' j (by omega) hj
def aa0 (bm pn w:Nat):LN->Nat | []=>0 | m::ms=>Nat.lor (bif m8 w m then bm else 0) (Nat.mul (aa0 bm pn w ms) pn)
theorem aa1 (N w:Nat):∀ P:LN,aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))<2^(P.length*N)
 | []=>by simp only [map_nil,aa0,length_nil,Nat.zero_mul,Nat.pow_zero];decide
 | p::ps=>by
  simp only [mp,aa0,lc,Nat.succ_mul,n6]
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos) (pl (Nat.le_add_left N _))) ?_
  change aa0 _ _ _ _*2^N<2^(ps.length*N+N);rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right (aa1 N w ps) (Nat.two_pow_pos N)
theorem aa2 (N w:Nat):∀ (P:LN) i j (_ :i<P.length) (_ :j<N),(aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
 | [],_,_,hi,_=>by cases hi
 | p::ps,i,j,hi,hj=>by
  simp only [mp,aa0,n3,n6];let A:=aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))
  have hb:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
  have hs:∀ k,(Nat.mul A (Nat.pow 2 N)).testBit k=(decide (k>=N)&&A.testBit (k - N)):=fun k=>by change (A*2^N).testBit k=_;rw [<-Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,getElem_cons_zero];rw [hs,decide_eq_false (by omega),bfa,bof];cases w.testBit p;exact bz _;change (2^N - 1).testBit j=true;rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  | succ i'=>
   have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i'*N+j)=false:=z1 (Nat.lt_of_lt_of_le hb (pl (by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega)))
   simp only [getElem_cons_succ];rw [h1,bfo,hs,Nat.succ_mul,decide_eq_true (by omega),bta,show i'*N+N+j - N=i'*N+j by omega]
   exact aa2 N w ps i' j (Nat.lt_of_succ_lt_succ hi) hj
theorem aa6 {T k:Nat} {P Q l:LN} {m:Nat} (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true) (hQ:Q.all (fun q=>Nat.blt q 64&& !(T.testBit q))=true) (hlt:m<2^(P.length*Q.length)) (hne:Nat.beq m (2^(P.length*Q.length) - 1)=false) (hcov:∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]):k9 (m4 T) k (l.map m4):=by
 have hex:∃ idx<P.length*Q.length,m.testBit idx=false:=Classical.byContradiction fun h=>by
  have heq:m=2^(P.length*Q.length) - 1:=eqb fun idx=>by
   rw [Nat.testBit_two_pow_sub_one];by_cases hi:idx<P.length*Q.length
   · simp only [hi,dt];cases hb:m.testBit idx;exact False.elim (h ⟨idx,hi,hb⟩);rfl
   · simp only [hi,df];exact z1 (Nat.lt_of_lt_of_le hlt (pl (by omega)))
  rw [heq,Nat.beq_refl] at hne;cases hne
 obtain ⟨d,hd,tb⟩:=hex
 have qp:0<Q.length:=Classical.byContradiction fun h=>by have:Q.length=0:=(by omega);rw [this,Nat.mul_zero] at hd;omega
 have hi:d/Q.length<P.length:=Nat.div_lt_of_lt_mul (Nat.mul_comm P.length Q.length▸hd)
 have hj:d%Q.length<Q.length:=Nat.mod_lt d qp
 have pi:=ae.mp hP P[d/Q.length] (getElem_mem hi);have qj:=ae.mp hQ Q[d%Q.length] (getElem_mem hj);simp only [ba,bl,bn] at pi qj
 intro _ _ run;obtain ⟨v,hv,ne⟩:=k5 run (r:=⟨P[d/Q.length],pi.1⟩) (s:=⟨Q[d%Q.length],qj.1⟩) (by rw [n1,n1,pi.2,qj.2];decide)
 obtain ⟨x,hx,rfl⟩:=mm.mp hv;apply ne;rw [n1,n1];exact hcov _ _ hi hj x hx ((Nat.mul_comm _ _▸Nat.div_add_mod d Q.length).symm▸tb)
def aa7:Nat->L t->L t->L (L t) | _,a,[]=>bif a.isEmpty then [] else [a.reverse] | 0,a,x::xs=>a.reverse::aa7 15 [x] xs | n+1,a,x::xs=>aa7 n (x::a) xs
def toC16 (l:L t):L (L t):=aa7 16 [] l
def aa8 (cs:L (L t)) (i:Nat):Option t:=match p5 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa9 {l:L t} {i:Nat} {x:t} (h:aa8 (toC16 l) i=some x):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 unfold aa8 at h;cases hb:p5 (toC16 l) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;rcases gm (p6 hb) (p6 h) with hm | hm;cases hm;exact hm
abbrev Tabs:=L u0×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.mts (t:Tabs):LN:=t.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2
abbrev q0:=Nat×Nat×Nat×L (L u0)×L (L LN)
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,n0,cs,nx):=c
 bif Nat.blt i n0 then (match aa8 cs i with | some ct=>k7b_2 k r a b z u v ct | none=>false)
 else match aa8 nx (Nat.sub i n0) with | some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&kd.all (p0 · s) | none=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):LN->Option LN
 | c0::c1::c2::c3::rest=>
  if Nat.blt c0 c.2.2.1&&ab0 c pq a b z u v c0 then some (c0::c1::c2::c3::rest)
  else if Nat.blt c1 c.2.2.1&&ab0 c pq a b z u v c1 then some (c1::c0::c2::c3::rest)
  else if Nat.blt c2 c.2.2.1&&ab0 c pq a b z u v c2 then some (c2::c0::c1::c3::rest)
  else if Nat.blt c3 c.2.2.1&&ab0 c pq a b z u v c3 then some (c3::c0::c1::c2::rest)
  else match rest with | h::tl=>if ab0 c pq a b z u v h then some (if Nat.blt h c.2.2.1 then h::c0::c1::c2::tl else c0::c1::c2::c3::tl) else none | []=>none
 | _=>none
def ab2 (c:q0) (rl:Nat) (pq:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else ab2s c pq a b z u v hs
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (pq hs:LN):Option LN:=
 let m:=Nat.lor kR kz
 ab2 c rl pq a b z false false m (ab2 c rl pq a b z false true (Nat.lor m kb) (ab2 c rl pq a b z true false (Nat.lor m ka) (ab2 c rl pq a b z true true (Nat.lor m (Nat.lor ka kb)) (some hs))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (pq:LN):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some hs else ab3 c rl a b z ka kb kR kz pq hs
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q hs:LN):Option LN:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y;let pq:=p++q
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) pq (some hs)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) pq h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) pq h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) pq h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | y::bs,_::q,_::sfs,pk,hs=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q hs with | none=>none | some hs'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | x::as,_::q,_::sfs,pk,hs=>
  match ab5 c rl s x p as q sfs pk hs with | none=>none | some hs'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | some (_::_::_::_::hs')=>some hs' | _=>none
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0 c T bm pn rm P Q ss hs'
def ab9 (u:B) (T k n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (nx:L (L LN)) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,cs,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,toC16 t.cuts,toC16 nx)
def ac2 (P Q:LN) (x:N4):Prop:=x.2.1<2^(P.length*Q.length)/\x.2.2.1<2^(P.length*Q.length)/\x.2.2.2<2^(P.length*Q.length)/\x.1<2^64/\∀ i j (_ :i<P.length) (_ :j<Q.length),x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i]/\x.2.2.1.testBit (i*Q.length+j)=x.1.testBit Q[j]/\x.2.2.2.testBit (i*Q.length+j)=(x.1.testBit P[i]!=x.1.testBit Q[j])
def ac3 (P Q:LN) (m:Nat) (l:LN):Prop:=m<2^(P.length*Q.length)/\∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]
theorem ac4 {P Q m1 m2 l1 l2} (h1:ac3 P Q m1 l1) (h2:ac3 P Q m2 l2):ac3 P Q (Nat.lor m1 m2) (l1++l2):=
 ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>by rw [n3,Bool.or_eq_false_iff] at hm;exact (ma.mp hw).elim (h1.2 i j hi hj w · hm.1) (h2.2 i j hi hj w · hm.2)⟩
theorem ac5 {P Q x} (hx:ac2 P Q x):ac3 P Q x.2.2.2 [x.1]:=
 ⟨hx.2.2.1,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;have hb:=(hx.2.2.2.2 i j hi hj).2.2;rw [hm] at hb;revert hb;cases x.1.testBit P[i]<;>cases x.1.testBit Q[j]<;>decide⟩
theorem ac6 {P Q pk p} {x:N4} (hx:ac2 P Q x) (hk:ac3 P Q pk p):ac3 P Q (Nat.lor pk x.2.2.2) (x.1::p):=by
 have c:=ac4 (ac5 hx) hk;rwa [show Nat.lor x.2.2.2 pk=Nat.lor pk x.2.2.2 from Nat.or_comm ..] at c
theorem ac7 (P Q:LN):∀ (ws:L N4),(∀ x ∈ ws,ac2 P Q x)->ac3 P Q ((ab1 ws).headD 0) (ws.map Prod.fst)
 | [],_=>⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
 | x::xs,hxs=>by
  have ih:=ac7 P Q xs fun y hy=>hxs y (.tail _ hy);have hx:=ac5 (hxs x (.head _))
  unfold ab1;cases hs:ab1 xs with
  | nil=>rw [hs,headD_nil] at ih;have lz:Nat.lor x.2.2.2 0=x.2.2.2:=eqb fun i=>(by rw [n3,bz,bof]);rw [headD_cons,mp,<-lz,<-singleton_append];exact ac4 hx ih
  | cons=>rw [hs,headD_cons] at ih;simpa only [headD_cons,mp,singleton_append] using ac4 hx ih
theorem ab2x {c rl pq a b z u v m o r} (h:ab2 c rl pq a b z u v m o=some r):∃ hs,o=some hs/\ab2 c rl pq a b z u v m (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz pq o r} (h:k7b_1 c rl s a b z ka kb kR kz pq o=some r):∃ hs,o=some hs/\k7b_1 c rl s a b z ka kb kR kz pq (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0 q1 at h;dsimp only at h
 cases e1:Nat.blt hi t.cuts.length
 · rw [e1,bcf] at h
   cases hn1:aa8 (toC16 nx) (Nat.sub hi t.cuts.length) with
   | none=>rw [hn1] at h;cases h
   | some sn=>
    rw [hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
    have ha:=ae.mp h0;rw [<-p2]
    exact m0 (a0 (p2 ..▸nk) (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨x,hx,rfl⟩:=mm.mp hw;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa9 hn1))
 · rw [e1,bct] at h;cases hg:aa8 (toC16 t.cuts) hi with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;exact v0 (ht'.1 ct (aa9 hg)) h
theorem ab2s_ok {R T t k nx pq a b o u v hs hs'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v hs=some hs'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases hs with _ | ⟨c0,_ | ⟨c1,_ | ⟨c2,_ | ⟨c3,rest⟩⟩⟩⟩
 · cases h
 · cases h
 · cases h
 · cases h
 · unfold ab2s at h;dsimp only at h
   split at h
   · exact ad0 ht hn nk (ba.mp ‹_›).2
   · split at h
     · exact ad0 ht hn nk (ba.mp ‹_›).2
     · split at h
       · exact ad0 ht hn nk (ba.mp ‹_›).2
       · split at h
         · exact ad0 ht hn nk (ba.mp ‹_›).2
         · cases rest with | nil=>cases h | cons hi _=>dsimp only at h;split at h;exact ad0 ht hn nk ‹_›;cases h
theorem ad2 {R T t k nx s x y kR o u v p q hs ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q hs=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m hs' hs'' ex},ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl pq a b z u v m (some hs')=some hs''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m hs' hs'' ex hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    exact ab2s_ok ht hn nk br
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.1 ht'.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {hs1 hs2},uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) pq (some hs1)=some hs2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz hs1 hs2 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp ((p0_eq ..).symm.trans hs');exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨_,g3,c4⟩:=ab2x h4;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,_,c1⟩:=ab2x g1
  cases u<;>cases v
  · exact cbr (ac4 hkR kz) (ep false false) c4
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨_,g3,r4⟩:=ab4x hpk;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,_,r1⟩:=ab4x g1
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {c:q0} {rl:Nat} {s P Q:LN} {x:N4}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 c rl s x p ws ww (ab1 ws) pk hs=some ho->∀ w ∈ ws,ac9 c rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hw;cases hw
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo w hw;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases pe:ab4 c rl s x hd (Nat.lor pk sf) p q hs with | none=>rw [pe] at hgo;cases hgo | some hs1=>
     rw [pe] at hgo;dsimp only at hgo
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,hs,hs1,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) w hw
       exact ⟨a,b,k,h1,h2,p'.trans (by rw [mp];exact perm_middle.symm),k',e'⟩
theorem ad4 {c:q0} {rl:Nat} {s P Q:LN}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 c rl s p ws ww (ab1 ws) pk hs=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 c rl s P Q (p++ws.map Prod.fst) x y\/ac8 c rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases bk0:ab5 c rl s hd p tl q (sf::sfs) pk hs with | none=>rw [bk0] at hgo;cases hgo | some hs1=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 c rl s hd p tl q (ab1 tl) pk hs=some hs1:=st▸bk0
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk y hy';exact .inl ⟨a,b,k,h1,h2,(Perm.cons x.1 p').trans hm,k',e'⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk x hx';exact .inr ⟨a,b,k,h1,h2,(Perm.cons y.1 p').trans hm,k',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩) (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (h:ab8 (q1 t k nx) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=(p0_eq ..).trans (an.mpr ⟨x,hx,Nat.beq_refl x⟩);rw [pr.2] at this;cases this
   let N:=t.xts.length;let wi:=s.map (ab7 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) (z7 N t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
   have fst:wi.map Prod.fst=s:=by rw [map_map];exact (map_congr_left fun _ _=>rfl).trans (map_id s)
   have hwi:∀ x ∈ wi,ac2 t.mts t.xts x:=fun x hx=>by
    obtain ⟨w,hw,rfl⟩:=mm.mp hx;unfold ab7
    have hu:=aa1 N w t.mts;have q1:aa0 1 2 w (t.xts.map (Nat.pow 2))<2^N:=by simpa only [Nat.mul_one] using aa1 1 w t.xts
    have hv:=z8 N t.mts.length _ q1
    refine ⟨hu,hv,Nat.xor_lt_two_pow hu hv,lt w hw,fun i j hi hj=>?_⟩
    have eu:=aa2 N w t.mts i j hi hj
    have ev:(Nat.mul (aa0 1 2 w (t.xts.map (Nat.pow 2))) (z7 N t.mts.length)).testBit (i*N+j)=w.testBit t.xts[j]:=by rw [z9 N t.mts.length _ q1 i j hi hj];simpa only [Nat.mul_one,Nat.add_zero] using aa2 1 w t.xts j 0 hj Nat.zero_lt_one
    exact ⟨eu,ev,by rw [n4,eu,ev]⟩
   intro k' hk run;cases k' with
   | zero=>exact Tm (run.1.mem_iff.mpr (.head _))
   | succ k'=>
    obtain ⟨a',b',r',d,u,v,hd,hp,_,_,_,fr,_,_,_,tl⟩:=run
    have hpr:=b9 tl _ (.head _);have hl:(a8 d a' b'::b2 u a' (b2 v b' r')).length<=k+1:=Nat.le_trans (c0 tl) (by omega)
    obtain ⟨a,ha,rfl⟩:=mm.mp (hp.mem_iff.mp (.head _));obtain ⟨c,hc,rfl⟩:=mm.mp (hp.mem_iff.mp (.tail _ (.head _)))
    have ac:a≠c:=fun e=>(nc.mp (hp.nodup_iff.mpr ndW)).1 (e▸.head _)
    rw [<-fst] at ha hc;obtain ⟨xa,hxa,ea⟩:=mm.mp ha;obtain ⟨xc,hxc,ec⟩:=mm.mp hc
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hpk) k' (by omega) tl
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 (0::1::2::3::hs) ho' fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hpk
def ad7 (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts
theorem mkDagCfg {u R T E t n0 bm pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 bm pn rm am P Q=true):DagCfg u R T E t n0 bm pn rm am P Q (toC16 t.cuts):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨h0,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl⟩
theorem levelStep_fast {u R T E t k nt Wp n0 bm pn rm am P Q cs nx} (hs:LN) (hC:DagCfg u R T E t n0 bm pn rm am P Q cs) (hI:LevelN u T k nt) (hnx:nx=toC16 nt) (h:ab9 u T k n0 bm pn rm am P Q cs nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,epn,ebm,erm,eam,eP,eQ,ecs⟩:=hC
 subst e0 epn ebm erm eam eP eQ ecs hnx;unfold ab9 at h;rw [bta] at h
 have lp:∀ (Ws:L LN) hs,k7b_0 (q1 t k nt) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0 at hl;cases h1:ab8 (q1 t k nt) T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def fOf (T:Nat) (x:Fin 6->B):B:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ae2 (T:Nat):Nat:=if T.testBit 0 then T^^^m5 else T
def ae3:L a3:=o1 [0,1,2,3,4,5]
def ae4 (r:a4) (i:Fin 6):B:=c1 r (ae3.getD i.val a5)
theorem ae5:∀ p:a4,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=fun p=>by
 unfold PEqualNP.MetaComplexity.tableIndex;rw [Fin.sum_univ_six]
 have hb:∀ k:Nat,(if p.val.testBit k=true then 2^k else 0)=(p.val/2^k%2)*2^k:=fun k=>by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  rcases m2o (p.val/2^k) with h | h<;>rw [h];simp only [bne_self_eq_false,bf,↓reduceIte,Nat.zero_mul];exact (Nat.one_mul _).symm
 simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,hb];have:=p.isLt;omega
theorem ae7 (T:Nat) (r:a4):c1 r (m4 T)=fOf T (ae4 r):=by
 have eq:ae4 r=fun i:Fin 6=>r.val.testBit i.val:=funext ((by decide+kernel:∀ (r:a4) (i:Fin 6),ae4 r i=r.val.testBit i.val) r)
 rw [n1];unfold fOf;rw [eq,ae5 r]
theorem ae8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:a4):c1 r ((d8 C.gates ae3).getD i a5)=(C.wires (ofFn (ae4 r))).getD i false:=by
 have hs:ofFn (ae4 r)=ae3.map (c1 r):=by change ofFn (c1 r ∘ fun i:Fin 6=>ae3.getD i.val a5)=_;rw [<-map_ofFn];rfl
 rw [<-f2,f4 _ _ _ (fun g hg=>(h g hg).1),hs];rfl
def ae9 (b0 b1 b2 b3 b4 b5:B):a4:=⟨((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0)+(bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0))%64,Nat.mod_lt _ (by decide)⟩
theorem af0:∀ (b0 b1 b2 b3 b4 b5:B) (i:Fin 6),ae4 (ae9 b0 b1 b2 b3 b4 b5) i=(match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by decide+kernel
theorem witOK_sound {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C) (heq:((d8 C.gates ae3).getD C.output a5==m4 T)=true):∀ x:Fin 6->B,C.eval (ofFn x)=fOf T x:=fun x=>by
 have hs:ae4 (ae9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=funext fun i=>by rw [af0];match i with | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
 rw [<-hs];change (C.wires (ofFn (ae4 _))).getD C.output false=_;rw [<-ae8 C h C.output _,eq_of_beq heq,ae7]
def af1 (a b:L B):Prop:=a.length=b.length/\∀ i,a.getD i false=true->b.getD i false=true
def af2 (w:L B) (g:Gate):L B:=w++[g.op.eval (g.inputs.map (w.getD · false))]
theorem af3 {a b:L B} {u v:B} (h:af1 a b) (hv:u=true->v=true):af1 (a++[u]) (b++[v]):=
 ⟨by simp only [length_append,lc,length_nil,h.1],fun i hi=>by
  simp only [gd] at hi ⊢;by_cases hl:i<a.length
  · rw [getElem?_append_left hl] at hi;rw [getElem?_append_left (h.1▸hl)];exact h.2 i (by simpa only [gd] using hi)
  · rw [getElem?_append_right (Nat.le_of_not_lt hl)] at hi;rw [getElem?_append_right (h.1▸Nat.le_of_not_lt hl),<-h.1];cases e:i - a.length with | zero=>rw [e] at hi;exact hv hi | succ=>rw [e] at hi;cases hi⟩
theorem af4 {a b:L B} {g:Gate} (hg:G3 g) (hn:e8 g=false) (h:af1 a b):af1 (af2 a g) (af2 b g):=af3 h fun hv=>by
 simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
 rcases hg with e | e | e<;>rw [e] at hv ⊢
 · simp only [GateOp.eval,ae,mm,id_eq] at hv ⊢;rintro _ ⟨i,hi,rfl⟩;exact h.2 i (hv _ ⟨i,hi,rfl⟩)
 · simp only [GateOp.eval,an,mm,id_eq] at hv ⊢;obtain ⟨_,⟨i,hi,rfl⟩,h1⟩:=hv;exact ⟨_,⟨i,hi,rfl⟩,h.2 i h1⟩
 · simp only [e8,e,Bool.true_eq_false] at hn
theorem af6 (qs:L Gate) (lq:∀ q ∈ qs,G3 q) (h0:qs.countP e8=0):∀ x y,af1 x y->af1 (qs.foldl af2 x) (qs.foldl af2 y):=by
 induction qs with
 | nil=>exact fun _ _ h=>h
 | cons q _ ih=>intro x y h;have hn:e8 q=false:=Bool.eq_false_iff.mpr (countP_eq_zero.mp h0 q (.head _));exact ih (fun r hr=>lq r (.tail _ hr)) (by rw [countP_cons,hn] at h0;exact h0) _ _ (af4 (lq q (.head _)) hn h)
theorem af5 (gs:L Gate) (lg:∀ g ∈ gs,G3 g) (hc:gs.countP e8<=1):
  ∀ a0 a1 a2 a3,af1 a0 a1->af1 a1 a2->af1 a2 a3->af1 (gs.foldl af2 a0) (gs.foldl af2 a1)\/af1 (gs.foldl af2 a2) (gs.foldl af2 a3):=by
 induction gs with
 | nil=>exact fun _ _ _ _ h _ _=>.inl h
 | cons g gs ih=>
  intro a0 a1 a2 a3 h01 h12 h23;have g0:=lg g (.head _);have lt:=fun q hq=>lg q (.tail _ hq)
  cases hn:e8 g
  · exact ih lt (by rw [countP_cons,hn] at hc;exact hc) _ _ _ _ (af4 g0 hn h01) (af4 g0 hn h12) (af4 g0 hn h23)
  · have hz:gs.countP e8=0:=by rw [countP_cons,hn] at hc;simp only [↓reduceIte] at hc;omega
    have e:g.op=GateOp.not:=by cases ho:g.op<;>simp only [e8,ho] at hn<;>first | rfl | cases hn
    cases v1:g.op.eval (g.inputs.map (a1.getD · false))
    · right;refine af6 gs lt hz _ _ (af3 h23 fun v2=>False.elim ?_)
      rw [e] at v1 v2;cases hin:g.inputs with | nil=>rw [hin] at v1;cases v1 | cons i _=>simp only [hin,mp,headD_cons,GateOp.eval,bn,Bool.not_eq_false'] at v1 v2;rw [h12.2 i v1] at v2;cases v2
    · exact .inl (af6 gs lt hz _ _ (af3 h01 fun _=>v1))
theorem g6 (gs:L Gate) (w:L a3) (lg:∀ g ∈ gs,F2 g) {rt p bk} (hp:g4 rt p bk) (hw:∀ v ∈ w,g2 bk (h8 v)):
  ∃ q bk',q<=p+gs.countP (!e8 ·)/\g4 rt q bk'/\∀ v ∈ d8 gs w,g2 bk' (h8 v):=by
 induction gs generalizing w p bk with
 | nil=>exact ⟨p,bk,Nat.le_add_right ..,hp,hw⟩
 | cons g gs ih=>
  have gg:∀ i,g2 bk (h8 (w.getD i a5)):=fun i=>by rw [gd];cases h:w[i]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact hw a (mem_of_getElem? h)
  have st:∃ q0 b0,q0<=p+(if e8 g then 0 else 1)/\g4 rt q0 b0/\g2 b0 (h8 (d7 w g))/\∀ v,g2 bk v->g2 b0 v:=by
   obtain ⟨o,l⟩:=g;obtain ⟨ho,hl⟩:=lg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at ho
   have pr (d:B):∃ q0 b0,q0<=p+1/\g4 rt q0 b0/\g2 b0 (h8 ((l.map (w.getD · a5)).foldr (d4 d) (if d then a5 else a6)))/\∀ v,g2 bk v->g2 b0 v:=by
    have un (v:a3):d4 d v (if d then a5 else a6)=v:=c6 fun i=>by cases d<;>simp only [bf,if_,it_,d5,c3,c2,bat,bof]
    match l with
    | []=>exact ⟨p,bk,by omega,hp,.inr (.inl ⟨!d,funext fun i=>by cases d;exact c3 i;exact c2 i⟩),fun _ h=>h⟩
    | [i]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p,bk,by omega,hp,gg i,fun _ h=>h⟩
    | [i,j]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p+1,_,Nat.le_refl _,⟨d,bk,_,_,hp,gg i,gg j,rfl⟩,by rw [show h8 (d4 d (w.getD i a5) (w.getD j a5))=f7 d (h8 (w.getD i a5)) (h8 (w.getD j a5)) from funext fun r=>by simp only [h8,d5,f7];cases d<;>rfl];exact .inl (.head _),fun _=>h3 _⟩
    | _::_::_::_=>simp only [lc] at hl;omega
   rcases ho with rfl | rfl | rfl;exact pr false;exact pr true
   refine ⟨p,bk,Nat.le_refl _,hp,?_,fun _ h=>h⟩
   cases l with | nil=>exact .inr (.inl ⟨true,funext fun i=>by change c1 i (a7 a5)=true;rw [c4,c2];rfl⟩) | cons i _=>rw [show h8 (d7 w ⟨.not,i::_⟩)=f6 (h8 (w.getD i a5)) from funext fun r=>c4 r _];exact h1 (gg i)
  obtain ⟨q0,b0,hq0,hp0,hz,inc⟩:=st
  obtain ⟨q,bk',hq,hp',fin⟩:=ih (w++[d7 w g]) (fun a ha=>lg a (.tail _ ha)) hp0 fun v hv=>(ma.mp hv).elim (fun h=>inc _ (hw v h)) (ms.mp ·▸hz)
  exact ⟨q,bk',by rw [countP_cons];cases hn:e8 g<;>simp only [hn,bnt,bnf,bf,it_,if_] at hq0 ⊢<;>omega,hp',fin⟩
def af9 (T p0 p1 p2 p3:Nat):B:=Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64&&Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2&&T.testBit p0&& !(T.testBit p1)&&T.testBit p2&& !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (ae2 T) Tp=true) (hnm:af9 T p0 p1 p2 p3=true) (_ :baseOK Tp [0,1,2,3,4,5] E=true) (hf:LowN true [0,1,2,3,4,5] Tp (V - 2)) {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t<V):False:=by
 have teq:(if T.testBit 0 then T^^^m5 else T)=Tp:=be hTp
 simp only [af9,ba,bl,bn] at hnm
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01⟩,h12⟩,h23⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
 obtain ⟨C,lg,hs,cor⟩:=h;change C.gates.length<=t at hs
 have lei:∀ (p q:Nat),Nat.beq (Nat.land p q) p=true->af1 (ofFn fun j:Fin 6=>p.testBit j) (ofFn fun j:Fin 6=>q.testBit j):=fun p q hle=>
  ⟨by simp only [length_ofFn],fun i hi=>by simp only [gd,List.getElem?_ofFn] at hi ⊢;split at hi;rename_i hl;simp only [hl,↓reduceDIte,Option.getD_some] at hi ⊢;have he:=congrArg (·.testBit i) (be hle);rw [n2,hi,bta] at he;exact he;cases hi⟩
 have n2c:2<=C.gates.countP e8:=Classical.byContradiction fun h2=>by
  have eb:∀ p (hp:p<64),(C.gates.foldl af2 (ofFn fun i:Fin 6=>p.testBit i)).getD C.output false=T.testBit p:=fun p hp=>by change C.eval _ =_;rw [cor];unfold fOf;have:=ae5 ⟨p,hp⟩;simp only at this;rw [this]
  rcases af5 C.gates (fun g hg=>(lg g hg).1) (by omega) _ _ _ _ (lei p0 p1 h01) (lei p1 p2 h12) (lei p2 p3 h23) with hm | hm
  · have h1:=hm.2 C.output ((eb p0 hp0).trans ht0);rw [eb p1 hp1,ht1] at h1;cases h1
  · have h1:=hm.2 C.output ((eb p2 hp2).trans ht2);rw [eb p3 hp3,ht3] at h1;cases h1
 have sm:∀ gs:L Gate,gs.countP e8+gs.countP (!e8 ·)=gs.length:=fun gs=>by induction gs with | nil=>rfl | cons g _ ih=>rw [countP_cons,countP_cons];cases e8 g<;>simp only [bf,bnf,bnt,it_,if_,lc]<;>omega
 have hsp:=sm C.gates;have g0':g4 (ae3.map h8) 0 (ae3.map h8):=rfl
 obtain ⟨q,bk,hq,bt,all⟩:=g6 C.gates ae3 lg g0' fun v hv=>.inl (m3m hv)
 have hT:g2 bk (h8 (m4 T)):=by
  rw [<-show (d8 C.gates ae3).getD C.output a5=m4 T from BitVec.eq_of_getLsbD_eq fun j hj=>(ae8 C lg C.output ⟨j,hj⟩).trans ((cor (ae4 ⟨j,hj⟩)).trans (ae7 T ⟨j,hj⟩).symm),gd]
  cases h:(d8 C.gates ae3)[C.output]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact all a (mem_of_getElem? h)
 have hit:g2 bk (h8 (m4 Tp)):=by
  rw [<-teq];cases hb0:T.testBit 0
  · exact hT
  · rw [show h8 (m4 (if true=true then T^^^m5 else T))=f6 (h8 (m4 T)) from funext fun r=>by change c1 r (m4 (T^^^m5))= !(c1 r (m4 T));rw [n1,n1,Nat.testBit_xor,show m5.testBit r.val=true by revert r;decide+kernel];cases T.testBit r.val<;>rfl];exact h1 hT
 have:=hf rfl q bk bt hit;omega
end

namespace Packed
def bt (v i:Nat):Bool:=Nat.testBit v i
abbrev BS:=Nat×Nat×List Nat
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+1024,ws)
def adv (s:BS) (n:Nat):BS:=(s.1>>>n,s.2.1-n,s.2.2)
def rH (c:Nat→Nat×Nat):Nat→Nat→BS→List Nat→List Nat
 | 0,_,_,a=>a.reverse
 | n+1,f,inp,a=>
  let s:=rf inp;let p:=c s.1;let b:=s.1>>>p.2
  if p.1=65536 then rH c n f (adv s (p.2+14)) ((b&&&16383)::a)
  else if p.1=65537 then rH c n (f+1) (adv s p.2) (f::a)
  else if p.1=65538 then rH c n f (adv s (p.2+4)) (ae0 (a.headD 0) ((b&&&15)+4) a)
  else if p.1=65539 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::a)
  else if p.1=65540 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::h::a)
  else if p.1=65541 then rH c n f (adv s (p.2+4)) ((f-1-(b&&&15))::a)
  else if p.1=65542 then rH c n f (adv s (p.2+7)) ((f-1-(b&&&127))::a)
  else if p.1=65543 then rH c n f (adv s (p.2+10)) ((f-1-(b&&&1023))::a)
  else if p.1=65544 then rH c n (f+2) (adv s p.2) ((f+1)::f::a)
  else rH c n f (adv s p.2) (p.1::a)
def hints (c:Nat→Nat×Nat) (o f:Nat) (d:List Nat):List Nat:=rH c o f (0,0,d) []
def rSt (ws:List (List Nat)) (w:Nat):Nat→BS→List Nat→List Nat×BS
 | 0,st,a=>(a.reverse,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→BS→List (List Nat)
 | 0,_=>[]
 | n+1,st=>let s:=rf st;let p:=rSt ws w ((s.1>>>nw)&&&15) (adv s (nw+4)) [];gW (mW rs s.1) p.1::rSs rs ws w nw n p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n (0,0,d)
def u8 (w:Nat):List Nat:=[w&&&0xffffffffffffffff,(w>>>64)&&&0xffffffffffffffff,(w>>>128)&&&0xffffffffffffffff,(w>>>192)&&&0xffffffffffffffff,(w>>>256)&&&0xffffffffffffffff,(w>>>320)&&&0xffffffffffffffff,(w>>>384)&&&0xffffffffffffffff,(w>>>448)&&&0xffffffffffffffff]
def gB:List Nat->List (List Nat) | a::b::r=>(u8 a++u8 b)::gB r | [a]=>[u8 a] | []=>[]
end Packed
open Packed
abbrev LA:=@LevelN_append
def g_bank:=gB [0xc0c0c0c0c0c0c0c030303030303030300c0c0c0c0c0c0c0cfafafafafafafafa50505050505050505454545454545454f0f00000f0f00000fcfcfcfcfcfcfcfc,0xfcfc0000fcfc0000ffccffccffccffccc8c8c8c8c8c8c8c8f300f300f300f3000000f0f00000f0f03300330033003300eeeeeeeeeeeeeeee4444444444444444,0x4040404040404043c3c3c3c3c3c3c3c00f000f000f000f0a8a8a8a8a8a8a8a8ff0cff0cff0cff0c32323232323232320f000f000f000f00f000f000f000f000,0xaeaeaeaeaeaeaeaedcdcdcdcdcdcdcdcf3f0f3f0f3f0f3f0cfcccfcccfcccfcccc00cc00cc00cc00fff0fff0fff0fff00e0e0e0e0e0e0e0efefefefefefefefe,0xfc00fc00fc00fc00fafa0000fafa000000cc00cc00cc00cc8c8c8c8c8c8c8c8cf4f4f4f4f4f4f4f4ffaaffaaffaaffaaeaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0,0xf8f8f8f8f8f8f8f8eeee0000eeee0000fcfc0c0cfcfc0c0c030003000300030010101010101010108888888888888888f3f30000f3f300000000fcfc0000fcfc,0xc0ccccc0c0cccccfcccfcccfcccfccca0a0a0a0a0a0a0a05500550055005500fcfcccccfcfcccccfb00fb00fb00fb00fcf0fcf0fcf0fcf0babababababababa,0xef00ef00ef00ef00c0f0c0f0c0f0c0f000fc00fc00fc00fcffaa0000ffaa0000abaaabaaabaaabaac0ccc0ccc0ccc0cc33303330333033300f0c0f0c0f0c0f0c,0xa0a0a0a0a0a0a0a73007300730073000f0a0f0a0f0a0f0afff00000fff00000ffff0c0cffff0c0c0ccc0ccc0ccc0cccfffcfffcfffcfffc0000fafa0000fafa,0x3322332233223322b0b0b0b0b0b0b0b0bbaabbaabbaabbaa2222222222222222afaaafaaafaaafaa0000eeee0000eeeefa00fa00fa00fa00f0a0f0a0f0a0f0a0,0xee00ee00ee00ee00ccff0000ccff0000f3003300f30033000f0f00000f0f0000cf00cf00cf00cf003f003f003f003f00404040404040404030f030f030f030f0,0xf030f030f030f030ff88ff88ff88ff88eecceecceecceeccff330000ff330000f3f03300f3f03300ff04ff04ff04ff04faf0faf0faf0faf0f0ff0000f0ff0000,0xff000000ff000000ccfcccfcccfcccfc33cc33cc33cc33ccf0fcf0fcf0fcf0fcaf00af00af00af000c0cfcfc0c0cfcfc7070707070707070cc88cc88cc88cc88,0xaa00aa00aa00aabb00bb00bb00bb0000fa00fa00fa00fa0e0eeeee0e0eeeeeacacacacacacacacefccefccefccefccffff3300ffff330000ff000000ff0000,0xeeee0e0eeeee0e0eccc0ccc0ccc0ccc0fefe0000fefe0000ff10ff10ff10ff105554555455545554050005000500050000ee00ee00ee00eefaaafaaafaaafaaa,0xf0c0f0c0f0c0f0c0ff8cff8cff8cff8cff30ff30ff30ff30eeaaeeaaeeaaeeaa50f050f050f050f00ff00ff00ff00ff0fff00f00fff00f000050f0f00050f0f0,0xcacacacacacacacaffff0f00ffff0f00ffccccccffcccccc0f0e0f0e0f0e0f0eaa00aa00aa00aa0011001100110011001010f0f01010f0f0f4f40000f4f40000,0xfefcfefcfefcfefcab00ab00ab00ab0044cc44cc44cc44ccefef0000efef00003434343434343434fbfafbfafbfafbfaf2f2f2f2f2f2f2f2f0faf0faf0faf0fa,0x33323332333233326666666666666666aba8aba8aba8aba8ffc0ffc0ffc0ffc0030203020302030200f0f0f000f0f0f0cc0ccc0ccc0ccc0cfafaaaaafafaaaaa,0xd0d0d0d0d0d0d0d03333000033330000cccc0000cccc00005450545054505450fffc0000fffc0000f5f50000f5f50000ececececececececfbfb0000fbfb0000,0xff54ff54ff54ff545000500050005000fbf0fbf0fbf0fbf0544454445444544400cccccc00ccccccfc0cfc0cfc0cfc0c5a5a5a5a5a5a5a5af4f40404f4f40404,0x3f0c3f0c3f0c3f0cf0f03000f0f03000eeeecccceeeeccccff50ff50ff50ff500c000c000c000c00cecececececececefff0ff00fff0ff00fcf8fcf8fcf8fcf8,0xefeeefeeefeeefee3000300030003000fca8fca8fca8fca8f0f01010f0f0101073507350735073507700770077007700f8f80000f8f80000fffafffafffafffa,0xf050f050f050f0505555000055550000aaaa0000aaaa00000000ffaa0000ffaafefafefafefafefaaeaeeeeeaeaeeeeef1f10000f1f10000ff44ff44ff44ff44,0x98989898989898980cfc0cfc0cfc0cfcf3c0f3c0f3c0f3c00a0aaaaa0a0aaaaac4c4c4c4c4c4c4c4a2a2a2a2a2a2a2a2aafaaafaaafaaafa5150515051505150,0xfff0f0f0fff0f0f0ffeeffeeffeeffee0f00ff000f00ff000b0a0b0a0b0a0b0afcff0000fcff0000fe00fe00fe00fe001e1e1e1e1e1e1e1e3636363636363636,0xcfcfcccccfcfccccaaa8aaa8aaa8aaa8ffaa0f0affaa0f0afbaafbaafbaafbaaf3f00000f3f000007777000077770000ff0cffccff0cffcc3300f3f03300f3f0,0xaaeeaaeeaaeeaaee3030f0f03030f0f0fcfcf0f0fcfcf0f0cfcecfcecfcecfcefcecfcecfcecfcecf0e0f0e0f0e0f0e0f8f88888f8f88888cceecceecceeccee,0x232223222322232255445544554455447474747474747474eaea0000eaea0000cfc0cfc0cfc0cfc0040c040c040c040c0e0c0e0c0e0c0e0c5550555055505550,0xc8fac8fac8fac8faf3f2f3f2f3f2f3f203fc03fc03fc03fcfc30fc30fc30fc300100010001000100ccc8ccc8ccc8ccc80404444404044444a4a4a4a4a4a4a4a4,0xfefe0000fefeb8b8b8b8b8b8b8b85c5c5c5c5c5c5c5cfcfc8c8cfcfc8c8c00500050005000504400440044004400feeefeeefeeefeee0303000003030000,0xa8aaa8aaa8aaa8aaafa0afa0afa0afa00e0efefe0e0efefec3c0c3c0c3c0c3c00054005400540054540054005400540000c0f0f000c0f0f0fafa0a0afafa0a0a,0x4544454445444544ffff0404ffff0404fffc0300fffc0300f4f44444f4f44444e0e00000e0e00000feccfeccfeccfeccc0c8c0c8c0c8c0c83230323032303230,0xfafaf0f0fafaf0f0f3a2f3a2f3a2f3a2103010301030103030fc30fc30fc30fc3f303f303f303f30c000c000c000c000eafaeafaeafaeafa0e0a0e0a0e0a0e0a,0x33f033f033f033f0bcbcbcbcbcbcbcbccdcccdcccdcccdccfef0fef0fef0fef0bb88bb88bb88bb882a2a2a2a2a2a2a2a0000fff00000fff05050f0f05050f0f0,0xd8d8d8d8d8d8d8d84c4c4c4c4c4c4c4c000c000c000c000c02020202020202028a8a8a8a8a8a8a8a5454444454544444fcfefcfefcfefcfeaeeeaeeeaeeeaeee,0xc8c0c8c0c8c0c8c0ff0aff0aff0aff0acf8acf8acf8acf8a55ff000055ff0000faf00000faf00000ffff1010ffff10100eee0eee0eee0eeefcf00000fcf00000,0xc0e0c0e0c0e0c0e54fc54fc54fc54fcababaaaaababaaaabafabafabafabafaf1f0f1f0f1f0f1f070700000707000004444cccc4444ccccdcfcdcfcdcfcdcfc,0xffff0e0effff0e0e9c9c9c9c9c9c9c9cfcfc0404fcfc04040030003000300030ae0cae0cae0cae0cc0c0ccccc0c0cccc3222322232223222e0eee0eee0eee0ee,0x737300007373000000ccf0fc00ccf0fc0f040f040f040f0403f003f003f003f030323032303230323070307030703070fa0afa0afa0afa0a1414141414141414,0x3e3e3e3e3e3e3e3ec0c0f0f0c0c0f0f0f4fcf4fcf4fcf4fc0808080808080808ccffccccccffcccc0504050405040504ffa0ffa0ffa0ffa0e2e2e2e2e2e2e2e2,0xe0c0e0c0e0c0e0c0fffcfcfcfffcfcfc0fcc0fcc0fcc0fcceaeeeaeeeaeeeaeeffff0300ffff03003f3c3f3c3f3c3f3cccaaccaaccaaccaa40cc40cc40cc40cc,0xe0a0e0a0e0a0e0a0fefe0e0efefe0e0e10f010f010f010f0fffc0f0cfffc0f0cf0fc00ccf0fc00ccfb00bb00fb00bb00cc44cc44cc44cc448c0c8c0c8c0c8c0c,0xffae0c0cffae0c0cf100f100f100f100af8caf8caf8caf8c3310331033103310c888c888c888c88888aa88aa88aa88aaffaf0000ffaf0000f3f00300f3f00300,0xffff00ccffff00ccf3f3f0f0f3f3f0f032fa32fa32fa32faafafaaaaafafaaaa00440044004400442e2e2e2e2e2e2e2efaaa0000faaa0000f5f0f5f0f5f0f5f0,0xfefe0404fefe0404fcf00c00fcf00c00faff0000faff0000c8ccc8ccc8ccc8ccefaaefaaefaaefaa0000e0e00000e0e01c1c1c1c1c1c1c1cffab0000ffab0000,0x445444544454445404cc04cc04cc04ccee22ee22ee22ee224f444f444f444f44ffff0f0cffff0f0c0ffc0ffc0ffc0ffc3c0c3c0c3c0c3c0cba30ba30ba30ba30,0xaaeaaaeaaaeaaaeac0c4c0c4c0c4c0c43f2a3f2a3f2a3f2a0e0e0c0c0e0e0c0c3a3a3a3a3a3a3a3a5054505450545054ff22ff22ff22ff228c888c888c888c88,0x8ccc8ccc8ccc8cccdcccdcccdcccdccc0444044404440444ffff8c8cffff8c8c10501050105010500000f4f40000f4f43000f0f03000f0f0ffaaff00ffaaff00,0xf4f0f4f0f4f0f4f00000f3f00000f3f0fdfd0000fdfd000050f0000050f000002300230023002300fffc0c0cfffc0c0cfffa0000fffa0000f0f05050f0f05050,0xa0aaa0aaa0aaa0aaafaeafaeafaeafaefefeeeeefefeeeeef000f0f0f000f0f01110111011101110dc50dc50dc50dc50ff300000ff300000c0f00000c0f00000,0xf0c0c0c0f0c0c0ceeeeaaaaeeeeaaaa00c000c000c000c00cae0cae0cae0cae0c080c080c080c08eac0eac0eac0eac0cc00cccccc00cccc0505000005050000,0xffff0f0affff0f0afcacfcacfcacfcacaeaaaeaaaeaaaeaab0f0b0f0b0f0b0f040f040f040f040f000fe00fe00fe00fefe0efe0efe0efe0efb88fb88fb88fb88,0x3700370037003700f444f444f444f444f0f30000f0f3000054ff000054ff00000000fffc0000fffca0f0a0f0a0f0a0f0f0fa0000f0fa0000f0f50000f0f50000,0xbbbbaaaabbbbaaaab0a0b0a0b0a0b0a0fafefafefafefafe00fcfcfc00fcfcfceeaa0000eeaa0000eefeeefeeefeeefef0fff0f0f0fff0f0bf00bf00bf00bf00,0xff0fff00ff0fff00ff33ff00ff33ff00ffccff00ffccff00feaafeaafeaafeaaddccddccddccddccffaeffaeffaeffae510051005100510040c040c040c040c0,0xfefe0c0cfefe0c0cf5f00500f5f005000404f4f40404f4f4b4b4b4b4b4b4b4b4ee0eee0eee0eee0e11ee11ee11ee11eeefe0efe0efe0efe03330330033303300,0xf0a00000f0a00f0affaa0f0affaa0054fcfc0054fcfc08aa08aa08aa08aafb08fb08fb08fb08335033503350335005fa05fa05fa05facfcacfcacfcacfca,0xff30ff00ff30ff000c0f0c0c0c0f0c0c303c303c303c303cfffc3300fffc330056565656565656560f00fff00f00fff0bebebebebebebebee0e0c0c0e0e0c0c0,0xe4e4e4e4e4e4e4e4aafafafaaafafafabbbabbbabbbabbbaf3330000f3330000fffefffefffefffef0fef0fef0fef0fe44f444f444f444f40700070007000700,0xc4c0c4c0c4c0c4cc0d0c0d0c0d0c0d0cd00cd00cd00cd00ccfeccfeccfeccfe3020302030203020fac8fac8fac8fac85f005f005f005f00f400f400f400f400,0xff0c0c0cff0c0c0cffaaaaaaffaaaaaaaaffaaaaaaffaaaa5500ff005500ff00fefefcfcfefefcfc0000eaea0000eaea88cc88cc88cc88ccc0eac0eac0eac0ea,0x404fcfc0404fcfcfff0af00fff0af001010fefe1010fefeefee0f00efee0f00fe32fe32fe32fe32e0f0e0f0e0f0e0f0fbc8fbc8fbc8fbc85504550455045504,0xcfcfc000cfcfc0300f3f00300f3f0a8a8aaaaa8a8aaaac0e0c0e0c0e0c0e0f0a00000f0a00000faf0aa00faf0aa000404fefe0404fefefbfa3300fbfa3300,0x44ff000044ff0000f888f888f888f888f800f800f800f800cf00ff00cf00ff00ff08ff08ff08ff080c3c0c3c0c3c0c3c57545754575457543c303c303c303c30,0x50dc50dc50dc50dc50ff000050ff0000f0f4f0f4f0f4f0f4dd00dd00dd00dd005544444455444444babafafababafafaeee0eee0eee0eee0eeff0000eeff0000,0xdc00dc00dc00dc00f500f500f500f5000000ccfc0000ccfcfa32fa32fa32fa320000f0300000f0300000f0fc0000f0fcfefeccccfefecccc4044404440444044,0xea00ea00ea00eaea00ea00ea00ea000d0c0d0c0d0c0d0cfc54fc54fc54fc540c040c040c040c04b030b030b030b030afaf0000afaf00005050000050500000,0x303000003030000020202020202020205554545455545454faeafaeafaeafaea3300ff003300ff00fffcff00fffcff00eaaaeaaaeaaaeaaaaeae0c0caeae0c0c,0xfcfcdcdcfcfcdcdcfefe1010fefe10101010fcfc1010fcfcfbf8fbf8fbf8fbf8aba0aba0aba0aba05c5cdcdc5c5cdcdcfabafabafabafabacfcf0000cfcf0000,0x5454040454540404c4c44444c4c44444c2c2c2c2c2c2c2c2ccfc0c0cccfc0c0ccdcdcccccdcdccccfb003300fb003300f4f4fcfcf4f4fcfcf0f08080f0f08080,0xf8faf8faf8faf8faf30cf30cf30cf30cf700f700f700f7000000c0f00000c0f0fffc0f00fffc0f00c0ff0000c0ff0000fefc0000fefc0000cc8ccc8ccc8ccc8c,0xb000b000b000b00f2f20000f2f20000ff0eff0eff0eff0e0e000e000e000e001f001f001f001f00baaabaaabaaabaaaf330f330f330f330cfff0000cfff0000,0x320032003200320004000400040004000404cccc0404cccc00fafafa00fafafafffafafafffafafabbb0bbb0bbb0bbb0ccdcccdcccdcccdcf0b0f0b0f0b0f0b0,0xf0fc0000f0fc0000bfaabfaabfaabfaafcdcfcdcfcdcfcdcfcf4fcf4fcf4fcf455aa55aa55aa55aa4050405040504050f0303030f03030300000fcf00000fcf0,0xeeaeeeaeeeaeeeae22aa22aa22aa22aa00ae00ae00ae00aefff30000fff30000ae00ae00ae00ae00f0c0c0c0f0c0c0c00300ff000300ff00ffa8ffa8ffa8ffa8,0x404eeee0404eeeef380f380f380f380c8f8c8f8c8f8c8f8fbaabbaafbaabbaacbc8cbc8cbc8cbc8cffccffccffccffc03300330033003300aaa0aaa0aaa0aaa,0xffff1100ffff1100ffff0f0effff0f0effee1100ffee1100a888a888a888a8880f00efee0f00efee1e1efefe1e1efefeffee3300ffee33001010fafa1010fafa,0x3300fbfa3300fbfafafa0202fafa02020050fafa0050fafafff00500fff00500acac8c8cacac8c8c0404545404045454f4f45454f4f45454bbccbbccbbccbbcc,0xf8f80808f8f808083838383838383838ffff0500ffff0500fffa0500fffa0500fffa0f0afffa0f0afffa0f00fffa0f00fbfa0000fbfa0000a8a0a8a0a8a0a8a0,0xf080f080f080f080ceceeeeececeeeee1050f0f01050f0f07575000075750000c0f0c0c0c0f0c0c03fcc3fcc3fcc3fccc3c2c3c2c3c2c3c23e3c3e3c3e3c3e3c,0xf040f040f040f040ffeeeeeeffeeeeeedcdcfcfcdcdcfcfcfefef0f0fefef0f0f010f010f010f010ffee0000ffee00008f888f888f888f880f080f080f080f08,0xaaeeeeeeaaeeeeee0030303000303030ff303030ff303030eca0eca0eca0eca04f004f004f004f0000f400f400f400f4fff4fff4fff4fff4ffbb0000ffbb0000,0xff3f0000ff3f00007f007f007f007f00ecfcecfcecfcecfc3130313031303130f8fcf8fcf8fcf8fc0c8c0c8c0c8c0c8cccfcfcfcccfcfcfcf0fcfcfcf0fcfcfc,0xeaeafafaeaeafafaf000ff00f000ff00cc00ff00cc00ff00fefeaaaafefeaaaa57005700570057003fc03fc03fc03fc01500150015001500ffeaffeaffeaffea,0xeeaa0000eeaacf30cf30cf30cf3000ba00ba00ba00baba00ba00ba00ba00f0300000f0300000fbaa0000fbaa0000cf0ccf0ccf0ccf0cff0cff00ff0cff00,0xc0c00000c0c00001111000011110000fc00cc00fc00cc00eeeaeeeaeeeaeeea0000faaa0000faaafcf0cc00fcf0cc00c030c030c030c03030c030c030c030c0,0xfeee0000feee0000ffee0f0effee0f0eeeee0c0ceeee0c0c62626262626262626060606060606060fc3c0c0cfc3c0c0cfcac0c0cfcac0c0cff3cff3cff3cff3c,0xfbf00000fbf00000fecefecefecefece5858585858585858fafa0808fafa0808afccafccafccafccfbf0bb00fbf0bb002c2c2c2c2c2c2c2ceeee0e00eeee0e00,0x5404540454045404dcfc0000dcfc0000363c363c363c363cf4fc0000f4fc0000f1f30000f1f300001e3c1e3c1e3c1e3cfefe0a0afefe0a0afafa3200fafa3200,0x3000fcfc3000fcfc0300fff00300fff0eb00eb00eb00eb00ff14ff14ff14ff14e8e8e8e8e8e8e8e8eaea0a0aeaea0a0a0c0eccee0c0ecceeffaa3300ffaa3300,0xfcfc0c00fcfc0c00ffffab00ffffab000f0cfffc0f0cfffcfff00300fff003003c3c0c0c3c3c0c0cab54ab54ab54ab54fefe0202fefe02020c00fcfc0c00fcfc,0x70007000700070007370737073707370eeaa0e0aeeaa0e0aff300f00ff300f00fcfc0cccfcfc0cccfaf8faf8faf8faf8a6a6a6a6a6a6a6a6efee0000efee0000,0xf3e2f3e2f3e2f3e25e5e5e5e5e5e5e5ee0e0eeeee0e0eeeeefefeeeeefefeeeeb888b888b888b8888b888b888b888b8876767676767676766666000066660000,0x45454444454544442e222e222e222e228a888a888a888a88ffff0cccffff0ccce222e222e222e222000e000e000e000e100010001000100000eeeeee00eeeeee,0xfcb8fcb8fcb8fcb85010501050105010f222f222f222f2222f222f222f222f22f020f020f020f0200f020f020f020f02d4d4d4d4d4d4d4d44455444444554444,0xa3a0a3a0a3a0a3a0f3a0f3a0f3a0f3a0555050505550505020222022202220224f4f44444f4f4444dcdcccccdcdcccccecec0000ecec0000f4f4f0f0f4f4f0f0,0xca0aca0aca0aca0aff32ff32ff32ff32cc04cc04cc04cc04c800c800c800c8005510551055105510c8c8ccccc8c8ccccb3a0b3a0b3a0b3a0aca0aca0aca0aca0,0xcc40cc40cc40cc40ce0ace0ace0ace0a3b0a3b0a3b0a3b0a330233023302330230f0303030f03030fcf0fcfcfcf0fcfc3a0a3a0a3a0a3a0aa2a0a2a0a2a0a2a0,0xfdfcfdfcfdfcfdfc30ba30ba30ba30ba3010301030103010ccee0000ccee0000080a080a080a080a005050500050505000dc00dc00dc00dcffdcffdcffdcffdc,0x3cfc3cfc3cfc3cfc7f7f00007f7f0000ff80ff80ff80ff80f0a0f000f0a0f0000f0a0f000f0a0f0010103030101030305d0c5d0c5d0c5d0ca8fca8fca8fca8fc,0xf7f70000f7f70000fbfbfafafbfbfafaff03ff00ff03ff00aafeaafeaafeaafeff02ff02ff02ff02fc00fcfcfc00fcfcfcfffcfcfcfffcfcfc3cfc3cfc3cfc3c,0xf3fcf3fcf3fcf3fc030c030c030c030cf2faf2faf2faf2fa0e0aeeaa0e0aeeaa4500450045004500ffbaffbaffbaffbaaaaeaaaeaaaeaaaef300ff00f300ff00,0xfefefafafefefafabbbb0000bbbb00004444000044440000f0f03030f0f03030eceeeceeeceeeceeceeeceeeceeeceee0c00cc000c00cc00cc330000cc330000,0xfffc8c8cfffc8c8c9898f8f89898f8f80300330003003300abab0000abab000054540000545400003f3f00003f3f0000c0c00000c0c000008080808080808080,0xefefe000efefefefe1e1efefe1e1efcfc1010fcfc1010eeee0202eeee0202b8f8b8f8b8f8b8f87474000074740000ab00fbf0ab00fbf0c9c8c9c8c9c8c9c8,0xc0c8c8c0c0c8c8c0c0cdcdc0c0cdcdcfff40404fff40404ffeeff0effeeff0eee000e00ee000e001100f1f01100f1f00f0eefee0f0eefee1000f0f01000f0f0,0xfefa0e0afefa0e0a0e0afefa0e0afefaff320000ff3200000c0cfefe0c0cfefeaea0aea0aea0aea0fac8c8c8fac8c8c8ffc8c8c8ffc8c8c8c8ff0000c8ff0000,0xfbfabbaafbfabbaab8a8b8a8b8a8b8a85353505053535050afacafacafacafacff230000ff2300005a5afafa5a5afafa51501100515011000b0afbfa0b0afbfa,0x302ffaa0302ffaafefcaa00fefcaa00be3cbe3cbe3cbe3c143c143c143c143c73f3000073f30000fbf30000fbf30000343c343c343c343c1c3c1c3c1c3c1c3c,0xcac0cac0cac0cac3010f0f03010f0f0fcec0000fcec00003350f3f03350f3f0fcf80c08fcf80c08ffaa0c08ffaa0c08fcfd0000fcfd0000ffaa0302ffaa0302,0xf2f2fafaf2f2fafaf2f20202f2f202025514551455145514aa28aa28aa28aa28c3c3c0c0c3c3c0c03f00fff03f00fff05414541454145414acac0c0cacac0c0c,0x33fc33fc33fc33fcfcfc3000fcfc3000fb00ab00fb00ab00ff04ff54ff04ff540300fffc0300fffc0f00fffc0f00fffc3300fffc3300fffc00ccfcfc00ccfcfc,0xf0fc000cf0fc000cfcff0c0cfcff0c0cfff00c00fff00c00ccff0c0cccff0c0cf4f50000f4f50000fffe0000fffe0000fffcff0cfffcff0cfc000c00fc000c00,0xff333300ff33330033c0f3f033c0f3f033ccf3fc33ccf3fcf3fc33ccf3fc33ccf0f01050f0f01050f3f30300f3f303000b0afbaa0b0afbaaf2f0f2f0f2f0f2f0,0x9090909090909090cf88cf88cf88cf88fc88fc88fc88fc883f083f083f083f08fc70fc70fc70fc7030f830f830f830f800f0c0f000f0c0f033f0330033f03300,0xffe0ffe0ffe0ffe010dc10dc10dc10dce000e000e000e0000cee0cee0cee0cee0044eeee0044eeee1a1a1a1a1a1a1a1a26262626262626269988998899889988,0xbfb0bfb0bfb0bfb0bf8cbf8cbf8cbf8cf322f322f322f322000eeeee000eeeeef1f01100f1f011000000f0e00000f0e0e0e0f0f0e0e0f0f0f1f1f0f0f1f1f0f0,0x4404440444044404b0b0f0f0b0b0f0f0545450505454505010105050101050503344334433443344bb44bb44bb44bb444a4a4a4a4a4a4a4a04f404f404f404f4,0xa5a0a5a0a5a0a5a0848484848484848448484848484848483320332033203320efecefecefecefec5055505050555050dcdc5050dcdc50508c8ccccc8c8ccccc,0x320232023202320237303730373037303530353035303530cafacafacafacafaffc8ffc8ffc8ffc804fc04fc04fc04fc23202320232023205350535053505350,0x8cfc8cfc8cfc8cfc8c008c008c008c00fb0afb0afb0afb0acc08cc08cc08cc08333030303330303000c8fafa00c8fafafefa0000fefa00000032003200320032,0xff000f00ff000f00ff505050ff5050505040504050405040bf30bf30bf30bf30f350f350f350f350acfcacfcacfcacfcaf50af50af50af508c8cfcfc8c8cfcfc,0xff2aff2aff2aff2a55405540554055406a6a6a6a6a6a6a6aeaeac0c0eaeac0c0c4c0c4c0c4c0c4c07030703070307030f200f200f200f200d0c0d0c0d0c0d0c0,0xffc0c0c0ffc0c0c0c300c300c300c300003c003c003c003c3c003c003c003c0082828282828282822828282828282828aa2aaa2aaa2aaa2a33c033c033c033c0,0x4540454045404545410541054105410ab88ab88ab88ab8810541054105410540202aaaa0202aaaafd00fd00fd00fd00aaeaeaeaaaeaeaea3f303f003f303f00,0xaeaefefeaeaefefe5151505051515050fc00ff00fc00ff003030fcfc3030fcfcfbfbf0f0fbfbf0f0efefccccefefcccc0054545400545454ff545454ff545454,0xaeaeaaaaaeaeaaaa000cf0fc000cf0fc0cff0c0c0cff0c0cffa2ffa2ffa2ffa2ffae0000ffae0000aa08aa08aa08aa08f3ff0000f3ff0000fefeaeaefefeaeae,0x20a020a020a020ad050d050d050d050cfc0cf00cfc0cf00ff8aff8aff8aff8a9a9a9a9a9a9a9a9afff30f00fff30f00f3f0f300f3f0f300a200a200a200a200,0xcc00cc00cc00cc00222022202220222c444c444c444c444f030f000f030f00070507050705070501144114411441144bbeebbeebbeebbeeffff33ccffff33cc,0x4c444c444c444c443330030033300300000cc0cc000cc0ccfffccfccfffccfccccc00c00ccc00c00fc0cfcccfc0cfccc0cfc0ccc0cfc0cccc00cc00cc00cc00c,0x30b030b030b030b0c080c080c080c080c8c8fafac8c8fafa3232fafa3232fafaff444444ff444444ff40ff40ff40ff408f008f008f008f00eaee0000eaee0000,0xcc0c0c0ccc0c0c0ceaeaeeeeeaeaeeeeccc0cc00ccc0cc00000c0c0c000c0c0c5454fcfc5454fcfc8c8c0c0c8c8c0c0cb0b03030b0b0303004040c0c04040c0c,0x676667666766676667670000676700006700670067006700ff98ff98ff98ff9806066666060666669090f0f09090f0f06f006f006f006f00abccefccabccefcc,0x1c1cfcfc1c1cfcfce300e300e300e300eeae0e0eeeae0e0effae0e0effae0e0e0054fefe0054fefe1a1afafa1a1afafa98d898d898d898d82424242424242424,0xf0fc10dcf0fc10dcee2e0e0eee2e0e0e3e0e3e0e3e0e3e0ef310f310f310f310ef0cef0cef0cef0cefee0300efee0300e3e0e3e0e3e0e3e0fcfc1c1cfcfc1c1c,0xefe00f00efe00f00ffe01f00ffe01f001e0e1e0e1e0e1e0ee1e0e1e0e1e0e1e0e1e10000e1e10000ffff1e1effff1e1e3310f3f03310f3f01110f3f01110f3f0,0xfff10e00fff10e00f10ef10ef10ef10efffe0100fffe010001fe01fe01fe01fe3e323e323e323e32efee0100efee010001ee01ee01ee01ee0f00efe00f00efe0,0x6466646664666466eefe0e0eeefe0e0e000ee0ee000ee0eeeee00e00eee00e00feee0e0efeee0e0e4444e4e44444e4e41110f1f01110f1f0fffe0e0efffe0e0e,0xa4e4a4e4a4e4a4e4ffae0404ffae0404fff40b00fff40b000bf40bf40bf40bf40054f4f40054f4f4f0e0f000f0e0f000554455045544550410f0f0f010f0f0f0,0xfefa0c00fefa0c00cbcbc8c8cbcbc8c83734373437343734fbfa0300fbfa03005b5a5b5a5b5a5b5a7b007b007b007b0044f4040444f40404a4a40404a4a40404,0xfefa0400fefa0400f4f00400f4f00400fbfa0100fbfa010001fa01fa01fa01faf1f00100f1f001003632363236323632cbcacbcacbcacbca00cafafa00cafafa,0xfbfa0b0afbfa0b0afafa3a0afafa3a0a3a0afafa3a0afafaf3f00100f3f00100585a585a585a585afcf00400fcf00400cd32cd32cd32cd32fffe0404fffe0404,0xd4d45454d4d45454f3f02300f3f0230023502350235023506300630063006300ff9cff9cff9cff9cccfe0404ccfe0404ccfe0c0eccfe0c0eccfc0404ccfc0404,0xffae8c8cffae8c8c8484040484840404f3007300f3007300fcf08c00fcf08c00ef8cef8cef8cef8c731073107310731023dc23dc23dc23dcf3002300f3002300,0x54a854a854a854a89c3c9c3c9c3c9c3cb43cb43cb43cb43c53007300530073004848c8c84848c8c83350735033507350bcacbcacbcacbcacffff3350ffff3350,0xfffe0302fffe03020302f3f20302f3f20302f3a20302f3a2fca80c08fca80c08f3f20302f3f20302f3a20302f3a203023c2c3c2c3c2c3c2c3c383c383c383c38,0xc3c6c3c6c3c6c3c6fcec0c4cfcec0c4cc3d2c3d2c3d2c3d2f3a03300f3a03300f0a03000f0a030000050c0f00050c0f00050f3f00050f3f00c0cfcac0c0cfcac,0xa9a8a9a8a9a8a9a83c363c363c363c363c343c343c343c343c1e3c1e3c1e3c1e3300f3003300f300aaeeeaeeaaeeeaeef0e0c0c0f0e0c0c0fcfd0c08fcfd0c08,0xebeb0000ebeb0000c0330000c0330000ffea1500ffea150015ea15ea15ea15eafcfc1414fcfc1414ffea3f00ffea3f001e1e3c3c1e1e3c3cfdfc0100fdfc0100,0xab00fffcab00fffcfffcab00fffcab00fffe0300fffe0300c300ff00c300ff00ff3cff00ff3cff00ff3c0000ff3c0000c3ff0000c3ff00007d7d00007d7d0000,0xff10ff54ff10ff54fbf0ab00fbf0ab000000fbf00000fbf00054f0f40054f0f4f0f40054f0f400543354335433543354abccabccabccabcc0c0c04040c0c0404,0xaba8abaaaba8abaa55545504555455040e0afeaa0e0afeaafcfc3c0cfcfc3c0c3c0cfcfc3c0cfcfcfc300c00fc300c00040f0404040f0404ef00ab00ef00ab00,0xfffc0fccfffc0fcc30c0f0f030c0f0f0f0f030c0f0f030c0565a565a565a565a1e5a1e5a1e5a1e5a45ba45ba45ba45baff3c0c0cff3c0c0c51ae51ae51ae51ae,0x3666366636663666feee0cccfeee0ccc03f0030003f00300f0f01000f0f01000595a595a595a595a4b5a4b5a4b5a4b5af3303300f3303300f0303000f0303000,0xa4a44444a4a444440a0eeaee0a0eeaee6566656665666566fcf88c88fcf88c886366636663666366eeea0e0aeeea0e0a5666566656665666feee0444feee0444,0x66006600660066000606060606060606f6f6f6f6f6f6f6f6f088f088f088f0880f880f880f880f880f3c3c3c0f3c3c3c0b0abbaa0b0abbaafb0abbaafb0abbaa,0x272227222722272274447444744474440b080b080b080b0874707470747074706622662266226622bf88bf88bf88bf88d888d888d888d8889900990099009900,0xe4e0e4e0e4e0e4ef1a0f1a0f1a0f1a01f0a1f0a1f0a1f0afe50fe50fe50fe5040ee40ee40ee40ee04ee04ee04ee04ee10fa10fa10fa10fa4744474447444744,0xe2e20000e2e20000fc10fc10fc10fc1010fc10fc10fc10fcd1c0d1c0d1c0d1c03f2e3f2e3f2e3f2ec0eec0eec0eec0ee2eee2eee2eee2eeee0e4e0e4e0e4e0e4,0xdc10dc10dc10dc1032fe32fe32fe32fe30fe30fe30fe30fefe30fe30fe30fe3064646464646464641d0c1d0c1d0c1d0c0c0ceeee0c0ceeeee2eee2eee2eee2ee,0xcceeee00cceeee0ece0ece0ece0ecee0ece0ece0ece0ec0e020e020e020e02fef2fef2fef2fef211cc11cc11cc11ccf1c0f1c0f1c0f1c01f0c1f0c1f0c1f0c,0xfe10fe10fe10fe1010fe10fe10fe10fe1f101f101f101f10f1e0f1e0f1e0f1e01f0e1f0e1f0e1f0e33ee33ee33ee33ee3f0e3f0e3f0e3f0ef3e0f3e0f3e0f3e0,0xe0e0e000e0e0eff0e0e0eff0e0e0efff10000fff10000f1ff0000f1ff000000fefefe00fefefefffefefefffefefefeff0000feff00000efe0efe0efe0efe,0xef000f00ef000f00cccc0c0ccccc0c0caaaa0a0aaaaa0a0af1f00000f1f000000fee0fee0fee0fee0000f0fe0000f0fe0010f0f00010f0f0fef00000fef00000,0xe0ee0000e0eee0ee0000e0ee00000000efee0000efee0000eefe0000eefeffff1110ffff11100000eee00000eee00000feee0000feeefff01110fff01110,0xf0fefefef0fefefe0f0e0e0e0f0e0e0e1100f1001100f10000ee000e00ee000e4444040444440404f1001100f10011000e00ee000e00ee000e00eeee0e00eeee,0xf3d0f3d0f3d0f3d0dcd0dcd0dcd0dcd0c0f2c0f2c0f2c0f232f232f232f232f20eee0e0e0eee0e0efeeefefefeeefefeee0e0e0eee0e0e0eeefefefeeefefefe,0xe2f2e2f2e2f2e2f2d1d0d1d0d1d0d1d0ef22ef22ef22ef22fe22fe22fe22fe22cc22cc22cc22cc22cf02cf02cf02cf02fc20fc20fc20fc203f223f223f223f22,0x30f430f430f430f4f4a0f4a0f4a0f4a0f4b0f4b0f4b0f4b0b0f4b0f4b0f4b0f44f404f404f404f407340734073407340fb40fb40fb40fb40bf04bf04bf04bf04,0x370437043704370400f4f4f400f4f4f4fff4f4f4fff4f4f4f4ff0000f4ff0000fff40000fff40000f404f404f404f404f430f430f430f430f4c4f4c4f4c4f4c4,0xb8fcb8fcb8fcb8fcf4f00000f4f00000e4a0e4a0e4a0e4a0b0fcb0fcb0fcb0fc4f4c4f4c4f4c4f4cfcb0fcb0fcb0fcb04f0a4f0a4f0a4f0aff040404ff040404,0xf0f40000f0f4ffff0f04ffff0f040f440f440f440f44cf44cf44cf44cf44f340f340f340f340fc44fc44fc44fc443f043f043f043f047430743074307430,0xbf0cbf0cbf0cbf0cfbc0fbc0fbc0fbc0fb50fb50fb50fb5040fa40fa40fa40fabb00fbf0bb00fbf0b000f0f0b000f0f00044f0f40044f0f43074307430743074,0xf0404040f040404000044f4000044f4f744f744f744f7444f4e4f4e4f4e4f4ef4e4f4e4f4e4f4e4ef44ef44ef44ef44fe44fe44fe44fe44e4e40000e4e40000,0xfca0fca0fca0fca03f203f203f203f20fc4cfc4cfc4cfc4c0c0cecec0c0cecec0cec0cec0cec0cecf444f4f4f444f4f444f4f4f444f4f4f4f0f4f4f4f0f4f4f4,0xefa0efa0efa0efa0bfa0bfa0bfa0bfa0a500a500a500a5005a005a005a005a001212121212121212dedededededededecca0cca0cca0cca0cf80cf80cf80cf80,0x3272327232723272cd88cd88cd88cd883722372237223722acecacecacecacec5c4c5c4c5c4c5c4c5a0a5a0a5a0a5a0a1b0a1b0a1b0a1b0a5c505c505c505c50,0x8fa08fa08fa08fa5252525252525252fc04fc04fc04fc04c5c0c5c0c5c0c5c03f3a3f3a3f3a3f3ac0fac0fac0fac0fa3afa3afa3afa3afac8d8c8d8c8d8c8d8,0xcfc8cfc8cfc8cfc8cdc8cdc8cdc8cdc83732373237323732cacafafacacafafafacafacafacafaca30fa30fa30fa30fa0cfe0cfe0cfe0cfefe0cfe0cfe0cfe0c,0xfefa0000fefa0032323200323232ff323232ff3232323f323f323f323f32cdc0cdc0cdc0cdc0cdff0000cdff0000fe04fe04fe04fe0404fe04fe04fe04fe,0x3200fafa3200fafa0000c8fa0000c8fac8fa0000c8fa00000000fbfa0000fbfa00ccfafe00ccfafe0000fa320000fa320000fafe0000fafeffff0504ffff0504,0x3332323233323232fa323232fa323232fafefefefafefefe05040404050404040000ccfe0000ccfe0ffa0ffa0ffa0ffa05f005f005f005f033fa33fa33fa33fa,0x3f0a3f0a3f0a3f0acfc4cfc4cfc4cfc4c0cec0cec0cec0ce32fa323232fa3232fefafefefefafefe0405040404050404c8fac8c8c8fac8c8ccfefefeccfefefe,0xcacecacecacecacec5c4c5c4c5c4c5c4fe0afe0afe0afe0af00af00af00af00acc0acc0acc0acc0acf0acf0acf0acf0af302f302f302f302fc08fc08fc08fc08,0xdc0cdc0cdc0cdc0c0cdc0cdc0cdc0cdcdcff0000dcff0000dc88dc88dc88dc88dc8cdc8cdc8cdc8c8cdc8cdc8cdc8cdcef40ef40ef40ef40bf10bf10bf10bf10,0x3f103f103f103f105c0c5c0c5c0c5c0cff8c8c8cff8c8c8cfc8cfc8cfc8cfc8c732273227322732280f080f080f080f000dcdcdc00dcdcdcffdcdcdcffdcdcdc,0xdcd8dcd8dcd8dcd87300330073003300efc0efc0efc0efc0aff0aff0aff0aff00c5c0c5c0c5c0c5cffff3310ffff3310cf40cf40cf40cf40fc50fc50fc50fc50,0x2e0c2e0c2e0c2e0cdc50dcdcdc50dcdc8caf8c8c8caf8c8c50dcdcdc50dcdcdcaf8c8c8caf8c8c8cccdcdcdcccdcdcdcffffaf8cffffaf8c7372737273727372,0x40ea40ea40ea40ea5cfc5cfc5cfc5cfcac0cac0cac0cac0ccac0cac0cac0cac03a303a303a303a3074fc74fc74fc74fcb830b830b830b830e2c0e2c0e2c0e2c0,0xcaa0caa0caa0caaffff0302ffff03020000fca80000fca8fca80000fca80000c0aac0aac0aac0aa51f3000051f30000fe54fe54fe54fe5454fc000054fc0000,0x3050305030503050c0a0c0a0c0a0c0a0fcfafcfafcfafcfa0c0a0c0a0c0a0c0af3faf3faf3faf3fa030a030a030a030a0000f3a20000f3a2f3a20000f3a20000,0x302230223022302203220322032203220000f3f20000f3f2f3f20000f3f2000000f200f200f200f20000fcf80000fcf8fcf80000fcf80000ccaa0000ccaa0000,0xccdcfcfcccdcfcfc33220302332203020044c0c40044c0c4ffeecfceffeecfcecc880c08cc880c080000fcec0000fcecfceefceefceefceecfeecfeecfeecfee,0xffff0d0cffff0d0c54fe54fe54fe54fec0ea0000c0ea0000c0cac0cac0cac0cafcf40000fcf40000f3f10000f3f10000fcfe0000fcfe0000cc8c0c0ccc8c0c0c,0xf444fcccf444fccce0eec0cce0eec0ccefeecfccefeecfcc0eee0ccc0eee0cccfeeefcccfeeefccc0000ecfc0000ecfc88ccf8fc88ccf8fc0000f8fc0000f8fc,0x3f2a3f003f2a3f007350f3f07350f3f0dc50fcf0dc50fcf07300f3007300f300fbfaf3f0fbfaf3f0fefafcf0fefafcf0fb00f300fb00f3004f44cfcc4f44cfcc,0xcfcecfcccfcecfccfcecfcccfcecfcccf3f2f3f0f3f2f3f0fcf8fcf0fcf8fcf0cf8acf00cf8acf00f3a2f300f3a2f3000302030003020300fca8fc00fca8fc00,0x2322030023220300aeee0cccaeee0ccc5444fccc5444fccc5150f3f05150f3f00b0a03000b0a03005450fcf05450fcf00e0a0c000e0a0c00fefe5454fefe5454,0xffea0000ffea0000fbeafbeafbeafbeaea22ea22ea22ea221504150415041504ea2aea2aea2aea2abf80bf80bf80bf80eaeec0cceaeec0cc4544cfcc4544cfcc,0xfcc0fcc0fcc0fcc0eaaa0000eaaa000000eaeaea00eaeaeaffeaeaeaffeaeaeaefeaefeaefeaefeaea0aea0aea0aea0a1510151015101510eaff0000eaff0000,0xc0f30000c0f30000ffff3f0cffff3f0cbfaebfaebfaebfae2e2a2e2a2e2a2e2ac3c30000c3c300003c3c00003c3c0000c0fcc0fcc0fcc0fcfff03f00fff03f00,0xfe02fe02fe02fe02ffa80000ffa80000cacaeaeacacaeaea4540454045404540bfbabfbabfbabfba3a2a3a2a3a2a3a2a3f0c3f003f0c3f005140514051405140,0x5400ff005400ff00ffabff00ffabff00ab00ff00ab00ff00ff54ff00ff54ff00ffff0054ffff005400040004000400040010001000100010fcfc5454fcfc5454,0x54f454f454f454f4f454f454f454f45444445454444454541010545410105454dcdc5454dcdc5454775477547754775454dc54dc54dc54dcdc54dc54dc54dc54,0xfc300000fc300000febafebafebafeba03cc03cc03cc03ccbafebafebafebafe540054545400545454ff545454ff545450505454505054545f545f545f545f54,0xfcf0fc00fcf0fc00f3000300f3000300ff0cfffcff0cfffcaca8aca8aca8aca8feaefeaefeaefeaeaefeaefeaefeaefefc30fc00fc30fc000000fc300000fc30,0x5455545454555454aafefefeaafefefeaaa8a8a8aaa8a8a8fc0c0c0cfc0c0c0cfeaa0000feaa0000fc0cfc00fc0cfc000300f3000300f30000fc000c00fc000c,0xf704f704f704f70400aeaeae00aeaeaeffaeaeaeffaeaeae0e0eaeae0e0eaeaeae22ae22ae22ae228e8e8e8e8e8e8e8e51ff000051ff0000aea2aea2aea2aea2,0xf3f33300f3f33300f0ff000cf0ff000c0cf00cf00cf00cf05dff00005dff0000ff0cf300ff0cf300f00cf00cf00cf00c55f7000055f70000fff30c00fff30c00,0xef20ef20ef20ef20aaaeaeaeaaaeaeae5504040455040404f303f300f303f300a3a2a3a2a3a2a3a2f3c0f300f3c0f300ff3f0c0cff3f0c0ce2a2e2a2e2a2e2a2,0xfafa8a8afafa8a8a00bababa00bababaffbababaffbabababa0aba0aba0aba0aba88ba88ba88ba88ffba0000ffba000045ff000045ff0000ba8aba8aba8aba8a,0x3a3ababa3a3ababaca8aca8aca8aca8acf03cf00cf03cf008b8a8b8a8b8a8b8a30cc30cc30cc30ccefaa0000efaa0000cc30cc30cc30cc300f00ff300f00ff30,0xffff0fccffff0fccf0330000f0330000fc30fcf0fc30fcf0fcf0f0f0fcf0f0f0fdf50000fdf50000f1f50000f1f50000ffff0e0affff0e0aaabababaaabababa,0xeafa0000eafa0000f7f50000f7f50000ffff0b0affff0b0abbfabbfabbfabbfaaaeefafeaaeefafeaaeafafaaaeafafa0000faba0000faba0000faea0000faea,0xcccfcfc0cccfcfcf0f000c0f0f000c0577700005777000050705070507050701150115011501150f3c0f3f0f3c0f3f000f0000000f000000000eafa0000eafa,0x75770000757700000000eeae0000eeae0c0cccfc0c0cccfc5550050055500500fffaafaafffaafaa0000eeea0000eeea0550055005500550affaaffaaffaaffa,0xafaeaeaeafaeaeaefaeaeaeafaeaeaeaf5f4f4f4f5f4f4f4cfc0cfcccfc0cfccc0cfc0ccc0cfc0ccf0fcc0ccf0fcc0cc0000eaee0000eaee0f0ccfcc0f0ccfcc,0x2232323222323232bbbabababbbababaeeeaeaeaeeeaeaeadddcdcdcdddcdcdcfabababafabababa50545454505454540a0e0e0e0a0e0e0ef000f300f000f300,0x54505454545054540e0a0e0e0e0a0e0eff0fff0cff0fff0caeafaeaeaeafaeaeeafaeaeaeafaeaeaf4f5f4f4f4f5f4f4eeaeaeaeeeaeaeae4454545444545454,0x101000001010000aeeeaeaeaeeeaeae54445454544454543222323232223232babbbabababbbabaeaeeeaeaeaeeeaeadcdddcdcdcdddcdcbafabababafababa,0xffb0ffb0ffb0ffb0b000b000b000b0000b0b00000b0b00002f002f002f002f000d000d000d000d00ee00eeeeee00eeeeeeffeeeeeeffeeee0e0e00000e0e0000,0xb300b300b300b3001300130013001300ec00ec00ec00ec0044ff444444ff4444004444440044444440404444404044444440444044404440ffffbb00ffffbb00,0x3b003b003b003b003100310031003100ce00ce00ce00ce00fa00fafafa00fafafafffafafafffafacdcd0000cdcd00003232000032320000cc80cc80cc80cc80,0xf0aaf0aaf0aaf0aa0faa0faa0faa0faa33aa33aa33aa33aa40405050404050507373505073735050ffffaf00ffffaf002323000023230000dcdc0000dcdc0000,0xbb003300bb0033004040c0c04040c0c01100330011003300ee00cc00ee00cc007530753075307530d5c0d5c0d5c0d5c04c0c4c0c4c0c4c0cc040c040c040c040,0xeeaacc00eeaacc00baba3030baba30303322330033223300cc88cc00cc88cc00af000f00af000f0005000f0005000f003232303032323030c8c8c0c0c8c8c0c0,0xffc0ff00ffc0ff00eaeaaaaaeaeaaaaaffff3f00ffff3f00d500d500d500d5001515000015150000afaa0f00afaa0f00faaaf000faaaf000bbaa3300bbaa3300,0xf3000000f30000ff0c0000ff0c000000a200a200a200a25d005d005d005d005151000051510000aeae0000aeae000000c0c0c000c0c0c03f00ff003f00ff00,0xff300000ff3075007500750075004545000045450000baba0000baba0000df00df00df00df00ff20ff20ff20ff200cff00000cff0000f3000000f3000000,0xc0f00000c0f0000f0ccf0ccf0ccf0cccf0fcc00cf0fcc00ccf0ccf0ccf0ccf08a0a8a0a8a0a8a0a030f0000030f0000babaaaaababaaaaaaabaaabaaabaaaba,0xcfcc0f00cfcc0f00fcccf000fcccf0000f0c0f000f0c0f00f0c0f000f0c0f000cf000f00cf000f0003000f0003000f003f0f33003f0f33002a0a2a0a2a0a2a0a,0xccfc0000ccfc0000a222a222a222a2220333000003330000fccc0000fccc00003f330f003f330f00f333f000f333f0000f030f000f030f003f000f003f000f00,0x3303330033033300cc0ccc00cc0ccc003f0033003f003300cf00cc00cf00cc00f0f0c0c0f0f0c0c02a222a222a222a223033000030330000cfcc0000cfcc0000,0xccc0c0c0ccc0c0cfcccfcfcfcccfcfcfaaafafafaaafafa3033303030333030c0ccc0c0c0ccc0c0eeaaeeeeeeaaeeeeccc0c0c0ccc0c0c0]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x1818181818181818
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[3,4],[0,1,2,5,6,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[8,16]
def s0_QM:List Nat:=[1,2,4,32,64,0x80]
def s0_C16:=toC16 s0_t.cuts
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 63 64 65 0xfff s0_PM s0_QM s0_C16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s0s:=Packed.states g_in3 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 15 [0x60a22107281c44a3a10e0c11e4920d34348f468998d09d1718589f8b113164aa14]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
def s0_x_2:=toC16 s0_d_2
def s0_d_3:=s0s 12 [0x60f143c00f1c3c30f08f1e207ea1e40784c8f243ea0f]
theorem s0_l_3:LevelN true s0_T 3 s0_d_3:=levelStep_fast (nx:=s0_x_2) (s0h 12 0 [0x340d00d]) s0_cfg s0_l_2 rfl (by decide+kernel)
def s0_x_3:=toC16 s0_d_3
def s0_d_4:=s0s 1 [7]
theorem s0_l_4:LevelN true s0_T 4 s0_d_4:=levelStep_fast (nx:=s0_x_3) (s0h 6 0 [0]) s0_cfg s0_l_3 rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 5:=lowSearch s0_B s0_l_4 (by decide+kernel)

def s1_T:Nat:=0xe8e8e8e8e8e8e8e8
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[3,5,6,7],[0,1,2,4])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide+kernel)
def s1_PM:List Nat:=[8,32,64,0x80]
def s1_QM:List Nat:=[1,2,4,16]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 0 15 16 0x1111 0xffff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nx:=[]) (s1h 0 0 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 4:=lowSearch s1_B s1_l_3 (by decide+kernel)

def s2_T:Nat:=0xacacacacacacacac
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[2,3,5,7],[0,1,4,6])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[4,8,32,0x80]
def s2_QM:List Nat:=[1,2,16,64]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 15 16 0x1111 0xffff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [7]
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nx:=[]) (s2h 0 0 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 3:=lowSearch s2_B s2_l_2 (by decide+kernel)

def s3_T:Nat:=0xabe8abe8abe8abe8
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0x3333333333333333,3,[0,3,2],false):=mkSlice (w:=0) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_3:SliceProp true s3_R s3_T (0x5555555555555555,5,[1,2,3],false):=mkSlice (w:=0) s3_B s0_B s0_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0x3333333333333333,3,[0,3,2],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0x5555555555555555,5,[1,2,3],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
 · exact s3_s_3
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(3,[(1,0,1)]),(3,[(1,0,2)]),(3,[(1,1,2)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(3,[(3,0,1)]),(3,[(2,1,2)]),(3,[(0,0,1)]),(3,[(1,0,1),(0,0,1)]),(3,[(2,0,1),(1,3,2)]),(3,[(3,0,1),(1,3,2)])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[3,5,6,7,8,9,11,13,15],[0,1,2,4,10,12,14])
set_option maxHeartbeats 0 in
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[8,32,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def s3_QM:List Nat:=[1,2,4,16,0x400,0x1000,0x4000]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 15 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (22,5) else (19,5)) else (bif bt v 4 then (17,5) else (4,5))) else (bif bt v 3 then (23,4) else (16,4))) else (bif bt v 2 then (65542,3) else (65537,3))) else (bif bt v 1 then (65544,2) else (65541,2)))
def s3s:=Packed.states g_in4 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_2:=s3s 3 [0xd024a3038115182b88021]
theorem s3_l_2:LevelN true s3_T 2 s3_d_2:=levelStep_fast (nx:=[]) (s3h 0 15 [0]) s3_cfg (LevelN_nil true s3_T 1) rfl (by decide+kernel)
def s3_x_2:=toC16 s3_d_2
def s3_d_3:=s3s 10 [0xe71e68025189c00a8c422a2a6810a824a2c3810b002c29003821c0948029]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=s3_x_2) (s3h 6 15 [0x5ccee6]) s3_cfg s3_l_2 rfl (by decide+kernel)
def s3_x_3:=toC16 s3_d_3
def s3_d_4:=s3s 22 [0x3347f90fb4944e1923fc07ce2a276830ac3ec5c3ec7ce0a2d4c2e987fd0f8418f805456d001580945a70016841e0010b800e291291f]
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nx:=s3_x_3) (s3h 20 15 [0x5fe8b0fc8b30bc99464461]) s3_cfg s3_l_3 rfl (by decide+kernel)
def s3_x_4:=toC16 s3_d_4
def s3_d_5:=s3s 8 [0x543ed07e50f9c1f183e287c00f8e1f]
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nx:=s3_x_4) (s3h 40 15 [0xa7c99a6c0434394e84c5364c799a4e5376392a4d5316391b51c78c]) s3_cfg s3_l_4 rfl (by decide+kernel)
def s3_x_5:=toC16 s3_d_5
def s3_d_6:=s3s 1 [15]
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nx:=s3_x_5) (s3h 4 15 [0xaa]) s3_cfg s3_l_5 rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 7:=lowSearch s3_B s3_l_6 (by decide+kernel)

def s4_T:Nat:=0x1898189818981898
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,7,15)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xff00ff00ff00ff00,5,[0,1,2],false):=mkSlice (w:=8) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xff00ff00ff00ff00,5,[0,1,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[3,4,7,11,12],[0,1,2,5,6,8,9,10,13,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[8,16,0x80,0x800,0x1000]
def s4_QM:List Nat:=[1,2,4,32,64,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 0x7ff 0x800 0x100200400801 0x7fffffffffffff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_5:=s4s 1 [15]
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nx:=[]) (s4h 0 1 [0]) s4_cfg (LevelN_nil true s4_T 4) rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 6:=lowSearch s4_B s4_l_5 (by decide+kernel)

def s5_T:Nat:=0x6666666666666666
def s5_R:List Nat:=[0,1]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=fun _ h=>by cases h
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[1,2],[0,3])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide+kernel)
def s5_PM:List Nat:=[2,4]
def s5_QM:List Nat:=[1,8]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 0 3 4 5 15 s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in2 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_2:=s5s 1 [3]
theorem s5_l_2:LevelN true s5_T 2 s5_d_2:=levelStep_fast (nx:=[]) (s5h 0 0 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 3:=lowSearch s5_B s5_l_2 (by decide+kernel)

def s6_T:Nat:=0x606060606060606
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s6_B s5_B s5_L (by decide+kernel)
def s6_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[1,2],[0,3,4,5,6,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,4]
def s6_QM:List Nat:=[1,8,16,32,64,0x80]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 63 64 65 0xfff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [7]
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nx:=[]) (s6h 0 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 4:=lowSearch s6_B s6_l_3 (by decide+kernel)

def s7_T:Nat:=0x9898989898989898
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s7_B s5_B s5_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[3,4,7],[0,1,2,5,6])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[8,16,0x80]
def s7_QM:List Nat:=[1,2,4,32,64]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 31 32 0x421 0x7fff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [7]
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nx:=[]) (s7h 0 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 4:=lowSearch s7_B s7_l_3 (by decide+kernel)

def s8_T:Nat:=0xead8ead8ead8ead8
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x3030303030303030,3,[0,3],true):=mkSlice (w:=4) s8_B s5_B s5_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0xff00ff00ff00ff,3,[1,2,0],false):=mkSlice (w:=0) s8_B s2_B s2_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f0,4,[0,3,1],true):=mkSlice (w:=4) s8_B s6_B s6_L (by decide+kernel)
theorem s8_s_3:SliceProp true s8_R s8_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s8_B s7_B s7_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x3030303030303030,3,[0,3],true),(0xff00ff00ff00ff,3,[1,2,0],false),(0xf0f0f0f0f0f0f0f0,4,[0,3,1],true),(0x3333333333333333,4,[0,3,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
 · exact s8_s_3
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[8,16,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s8_QM:List Nat:=[1,2,4,32,0x100,0x400,0x1000]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 4 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65537,1))
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 2 [0x17f1b09f1d]
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nx:=[]) (s8h 0 4 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl (by decide+kernel)
def s8_x_3:=toC16 s8_d_3
def s8_d_4:=s8s 3 [0x37c7e20f861b]
theorem s8_l_4:LevelN true s8_T 4 s8_d_4:=levelStep_fast (nx:=s8_x_3) (s8h 1 4 [1]) s8_cfg s8_l_3 rfl (by decide+kernel)
def s8_x_4:=toC16 s8_d_4
def s8_d_5:=s8s 1 [15]
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nx:=s8_x_4) (s8h 2 4 [1]) s8_cfg s8_l_4 rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 6:=lowSearch s8_B s8_l_5 (by decide+kernel)

def s9_T:Nat:=0xa8cca8cca8cca8cc
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
def s9_Z:List SliceD:=[]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=fun _ h=>by cases h
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide+kernel)
def s9_PM:List Nat:=[4,8,64,0x80,0x800,0x2000,0x8000]
def s9_QM:List Nat:=[1,2,16,32,0x100,0x200,0x400,0x1000,0x4000]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in4 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [15]
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nx:=[]) (s9h 0 0 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 4:=lowSearch s9_B s9_l_3 (by decide+kernel)

def s10_T:Nat:=0xbcbcbcbcbcbcbcbc
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s10_B s5_B s5_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[2,3,4,5,7],[0,1,6])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[4,8,16,32,0x80]
def s10_QM:List Nat:=[1,2,64]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 7 8 0x1249 0x7fff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in3 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [7]
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nx:=[]) (s10h 0 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 4:=lowSearch s10_B s10_l_3 (by decide+kernel)

def s11_T:Nat:=0xabe8ebc8abe8ebc8
def s11_R:List Nat:=[0,1,2,3,4]
def s11_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,5,21)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0x550000005500,3,[1,2],true):=mkSlice (w:=8) s11_B s5_B s5_L (by decide+kernel)
theorem s11_s_1:SliceProp true s11_R s11_T (0x5500550055005500,4,[4,1,2],true):=mkSlice (w:=8) s11_B s10_B s10_L (by decide+kernel)
theorem s11_s_2:SliceProp true s11_R s11_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s11_B s1_B s1_L (by decide+kernel)
theorem s11_s_3:SliceProp true s11_R s11_T (0xf0f00000f0f,3,[0,3,1],false):=mkSlice (w:=0) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_4:SliceProp true s11_R s11_T (0x5555000055550000,5,[1,2,3],false):=mkSlice (w:=16) s11_B s0_B s0_L (by decide+kernel)
theorem s11_s_5:SliceProp true s11_R s11_T (0x3333333333333333,4,[0,3,4,2],false):=mkSlice (w:=0) s11_B s9_B s9_L (by decide+kernel)
theorem s11_s_6:SliceProp true s11_R s11_T (0x3333000033330000,3,[0,3,2],false):=mkSlice (w:=16) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_7:SliceProp true s11_R s11_T (0xf0f00000f0f0000,3,[0,3,1],false):=mkSlice (w:=16) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_8:SliceProp true s11_R s11_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s11_B s4_B s4_L (by decide+kernel)
theorem s11_s_9:SliceProp true s11_R s11_T (0xffff0000ffff,6,[1,0,3,2],false):=mkSlice (w:=0) s11_B s8_B s8_L (by decide+kernel)
theorem s11_s_10:SliceProp true s11_R s11_T (0xffff0000ffff0000,7,[0,1,2,3],false):=mkSlice (w:=16) s11_B s3_B s3_L (by decide+kernel)
def s11_Z:List SliceD:=[(0x550000005500,3,[1,2],true),(0x5500550055005500,4,[4,1,2],true),(0xff000000ff0000,4,[0,1,2],false),(0xf0f00000f0f,3,[0,3,1],false),(0x5555000055550000,5,[1,2,3],false),(0x3333333333333333,4,[0,3,4,2],false),(0x3333000033330000,3,[0,3,2],false),(0xf0f00000f0f0000,3,[0,3,1],false),(0x5555555555555555,6,[1,2,3,4],false),(0xffff0000ffff,6,[1,0,3,2],false),(0xffff0000ffff0000,7,[0,1,2,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s11_s_0
 · exact s11_s_1
 · exact s11_s_2
 · exact s11_s_3
 · exact s11_s_4
 · exact s11_s_5
 · exact s11_s_6
 · exact s11_s_7
 · exact s11_s_8
 · exact s11_s_9
 · exact s11_s_10
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(4,[(1,0,1)]),(6,[]),(7,[]),(4,[(2,0,1)]),(8,[(3,0,1)]),(8,[(2,0,1)]),(4,[(3,0,1)]),(9,[(1,0,3)]),(9,[]),(9,[(1,0,3),(2,4,1)]),(8,[(0,0,1)]),(9,[(2,0,3)]),(4,[(0,0,1)]),(10,[(1,1,2),(2,4,0)]),(10,[(1,1,2)]),(10,[(2,1,2)]),(9,[(3,0,2)]),(9,[(2,0,3),(3,4,2)]),(4,[(3,1,2)]),(4,[(3,0,2)]),(10,[(0,1,2)]),(10,[(3,1,2)]),(8,[(2,0,1),(3,4,2)]),(4,[(1,0,2)]),(4,[(1,1,2)]),(8,[(0,0,1),(1,0,1)]),(10,[(2,1,2),(1,4,3)]),(10,[]),(4,[(2,1,2)]),(4,[(0,1,2)]),(10,[(1,2,3)]),(4,[(2,0,2)]),(10,[(2,1,3)]),(4,[(2,0,1),(3,3,2)]),(4,[(0,0,1),(1,0,1)]),(10,[(0,1,2),(1,1,2)]),(4,[(0,0,2)]),(10,[(2,2,3)]),(10,[(1,1,3)]),(10,[(1,1,2),(1,4,3)]),(10,[(2,1,3),(1,4,2)]),(10,[(2,2,3),(1,4,1)]),(4,[(2,0,1),(1,3,2)]),(10,[(0,1,2),(1,1,2),(3,4,5)]),(10,[(1,2,3),(2,4,1)]),(10,[(1,1,3),(2,4,2)]),(10,[(1,1,2),(2,4,3)]),(10,[(3,1,2),(1,4,3)]),(10,[(0,1,2),(1,1,2),(3,0,5)]),(4,[(1,0,2),(2,3,1)]),(10,[(2,2,3),(1,1,2)]),(8,[(3,0,1),(3,4,2)]),(10,[(3,1,2),(1,2,3)]),(10,[(1,1,2),(1,2,3)]),(10,[(0,1,2),(1,4,3)]),(10,[(1,1,2),(3,0,4),(1,2,3)]),(10,[(1,1,2),(3,0,4),(2,2,3)]),(4,[(0,0,2),(1,3,1)]),(4,[(1,1,2),(2,3,0)]),(10,[(2,1,2),(1,1,3)]),(10,[(2,1,3),(1,1,2)]),(10,[(1,1,2),(1,4,3),(3,0,5)]),(10,[(1,1,2),(3,0,4),(2,1,3)]),(10,[(1,1,2),(3,0,4),(1,1,3)]),(4,[(0,0,2),(3,3,1)]),(10,[(2,2,3),(1,1,3)]),(10,[(1,1,2),(1,1,3)]),(4,[(1,0,2),(0,3,1)]),(4,[(1,1,2),(0,3,0)]),(4,[(0,1,2),(3,3,0)]),(4,[(3,0,1),(1,3,2)]),(4,[(0,1,2),(1,3,0)]),(10,[(2,1,3),(1,2,3)]),(10,[(1,1,2),(3,0,4),(1,1,3),(2,2,3)]),(10,[(1,1,2),(1,1,3),(2,2,3)])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[3,6,7,8,9,11,13,14,15,19,21,22,23,24,25,27,29,31],[0,1,2,4,5,10,12,16,17,18,20,26,28,30])
set_option maxHeartbeats 0 in
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[8,64,0x80,0x100,0x200,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x20000000,0x80000000]
def s11_QM:List Nat:=[1,2,4,16,32,0x400,0x1000,0x10000,0x20000,0x40000,0x100000,0x4000000,0x10000000,0x40000000]
def s11_C16:=toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 81 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (65540,12) else (65538,12)) else (825,11)) else (bif bt v 10 then (645,11) else (641,11))) else (bif bt v 9 then (bif bt v 10 then (630,11) else (626,11)) else (bif bt v 10 then (348,11) else (103,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (98,11) else (97,11)) else (bif bt v 10 then (94,11) else (86,11))) else (bif bt v 9 then (bif bt v 10 then (85,11) else (83,11)) else (bif bt v 10 then (54,11) else (50,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (49,11) else (48,11)) else (bif bt v 10 then (47,11) else (46,11))) else (bif bt v 9 then (bif bt v 10 then (42,11) else (41,11)) else (bif bt v 10 then (37,11) else (33,11)))) else (bif bt v 8 then (bif bt v 9 then (65539,10) else (618,10)) else (bif bt v 9 then (92,10) else (91,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (45,10) else (40,10)) else (bif bt v 9 then (39,10) else (35,10))) else (bif bt v 8 then (bif bt v 9 then (32,10) else (30,10)) else (bif bt v 9 then (29,10) else (27,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (26,10) else (25,10)) else (82,9)) else (bif bt v 8 then (81,9) else (31,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (28,9) else (24,9)) else (bif bt v 8 then (23,9) else (22,9))) else (bif bt v 7 then (bif bt v 8 then (21,9) else (20,9)) else (bif bt v 8 then (18,9) else (14,9)))) else (bif bt v 6 then (bif bt v 7 then (19,8) else (17,8)) else (bif bt v 7 then (16,8) else (12,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (11,8) else (9,8)) else (bif bt v 7 then (1,8) else (0,8))) else (bif bt v 6 then (15,7) else (13,7))) else (bif bt v 5 then (bif bt v 6 then (10,7) else (8,7)) else (4,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (3,6) else (2,6)) else (65544,5)) else (bif bt v 4 then (65541,5) else (7,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (6,5) else (5,5)) else (65543,4)) else (bif bt v 3 then (65542,4) else (65537,4)))) else (65536,1))
def s11s:=Packed.states g_in5 g_bank 11
def s11h:=Packed.hints s11_code
abbrev s11L3:=LevelN true s11_T 3
theorem s11g3 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 2 81 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s11_PM s11_QM s11_C16 [] Wp hs=true):s11L3 Wp:=levelStep_fast (nx:=[]) hs s11_cfg (LevelN_nil true s11_T 2) rfl h
def s11d3_0:=s11s 40 [0xa4553405b9a0c683008d0640023411a190008d0f59a33055862080cc54a188201a3c310340f48468620800fd1e90c41000931c939011a0c801013410d03663821a06ccc06310d984686311a0820c623410c30e0367f83188111f8469888fc23461c203469282f4f0e08800bd08b0e017a08704400b19a08683c6821a011a0868,0x11a1393402691249e4c7249e35d8d026e6821a09acd04341a12b2c0235d8d01126821a0d22b962d1a08680ab0468320011]
set_option maxHeartbeats 0 in
theorem s11l3_0:s11L3 s11d3_0:=s11g3 (s11h 0 81 [0]) (by decide+kernel)
def s11d3_1:=s11s 40 [0x868575084a4d6821882d49ac2188f6434110016a78d044005ada086212b5458c5687e49368776341548e08681c25658d0384ad51c068c12c30953ac248d1821c110054e3821a2d0e392531e1c11009810e08803c40610d00880c21a3c06a84322b9842526485b863107085b86310226d08681a148a8c27c62ba492413427268,0x21442151a4c22a3106a841253806a845459001721aa10c85a21aa10c816a28210c42826821a320234110016a08d04405a0ed]
set_option maxHeartbeats 0 in
theorem s11l3_1:s11L3 s11d3_1:=s11g3 (s11h 0 81 [0]) (by decide+kernel)
def s11d3_2:=s11s 4 [0xd1da18614d69c1853021f930841a15462]
set_option maxHeartbeats 0 in
theorem s11l3_2:s11L3 s11d3_2:=s11g3 (s11h 0 81 [0]) (by decide+kernel)
def s11_d_3:=(s11d3_0++(s11d3_1++s11d3_2))
theorem s11_l_3:s11L3 s11_d_3:=(LA s11l3_0 (LA s11l3_1 s11l3_2))
def s11_x_3:=toC16 s11_d_3
abbrev s11L4:=LevelN true s11_T 4
theorem s11g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 3 81 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s11_PM s11_QM s11_C16 s11_x_3 Wp hs=true):s11L4 Wp:=levelStep_fast (nx:=s11_x_3) hs s11_cfg s11_l_3 rfl h
def s11d4_0:=s11s 40 [0x8f92f0231e4bc30e37858cc18ef0b1be355e3008c778c0c38de04f8d57bb16801e34690022e59002c668d37845cb37858c21aaf1a08783d7821a801a08780008d1a6f02086a3410b97820c3c265862d22c862d0b1865c6ac97831c858cd06355e08d0c72bdf831c811a0c6abc6031c81480c411009e062088041031a81065c6a,0x411a1866308d25523820c3086ac97858cc778604b5784e4b59058c]
set_option maxHeartbeats 0 in
theorem s11l4_0:s11L4 s11d4_0:=s11g4 (s11h 8 81 [0x27f3f14f8e7e3d]) (by decide+kernel)
def s11d4_1:=s11s 40 [0x25a4e85312d2b09686c9384b440c9df84b4add86949c085942198f0b284330b2ac2a82842ca66843922ca664cd04470bd0410cc17a12b1d02f4f043305e8418740bd007872042f402c3885e801c112017a0010e4085eac2a85e8e08740bd1392b05ef62b04686192a98cc020c331f60c32d1e0c3086a301864aa630c3255086a,0x3f0c79583a463cadfae54335c18f2740a82066afd02a1ca00c796a00f696a00e59684b615c9d0aa]
set_option maxHeartbeats 0 in
theorem s11l4_1:s11L4 s11d4_1:=s11g4 (s11h 9 84 [0x2530f97f2ff9fd6131]) (by decide+kernel)
def s11d4_2:=s11s 40 [0x1cb2d001b30c6a0439618d43663831a86ce406350f6c80c780550234320aa0468618903410c561b30d58d40bf540c820431e18d409e0ea8881b37818d4f07b431e06cc30519a813ca8146880447f20d447f2061e08fc234ac088fc28cd50be3e24d1a4e119fd50cc0863c9c31f0ba4e18f85b2b42c8c795863d5dcb423231e4e,0x4318f889c30c3c0d986186a043da18d43661851a8c02a8190462a0618901cb6950c6a1cb8612d1e1cb0c6a0d7]
set_option maxHeartbeats 0 in
theorem s11l4_2:s11L4 s11d4_2:=s11g4 (s11h 19 87 [0x2bfc7e21f84c63f3987e93584e5e2384c662b]) (by decide+kernel)
def s11d4_3:=s11s 40 [0xb24d4899e4d1090364d391215464c76683649a45268b220d06c9a580234691911e80b868d220306c9a84027c6a119fc40cdf821583a4215bf5c206680e081e05a60103540202066afd0081c8e2080412192e11e0042d0d998239a082239a08c2a8d9be270d984270c7842e1e1d502222a0458780036638d20875408886970c5a,0x9a2c897f9914c402086a2058059810ca4b481]
set_option maxHeartbeats 0 in
theorem s11l4_3:s11L4 s11d4_3:=s11g4 (s11h 14 81 [0x23f1faff1f87e02f8bfc7f1cfe02f805400be1]) (by decide+kernel)
def s11d4_4:=s11s 40 [0x40c9c7ca10b44ae10b436a10b408232355c08c8d500216a9aa01038435400858d40a00435400812a6ab90021aa0049478390021e1a642138222d938f04646a801281a8f40086a505a65a0451e4b043821a800778e34dc584b86b17c348be19c5e11aaf255b811a4780f021e040ba86c9ab24c23e41008c62017e31881737c6a,0x81cb4c970db00a608b4c961de109c103649c1]
set_option maxHeartbeats 0 in
theorem s11l4_4:s11L4 s11d4_4:=s11g4 (s11h 0 81 [0]) (by decide+kernel)
def s11d4_5:=s11s 40 [0xb2c813881904aa04e0b4b2348778e69383bc2849670905096409c244b274c41de4bc42064b17328f25c3d8ec17e1463041051a8c07791cc06c91cc08191e1e46e612154c042b1810929981b5299857b23a60ef23c3b8dd3042b2657b23c3a8bee7627760e32b76645a69b644b45b644b8731dc0ec5a871804b810de4b3c5a64b,0x1f3c02cc3e8bce12184a994e122a]
set_option maxHeartbeats 0 in
theorem s11l4_5:s11L4 s11d4_5:=s11g4 (s11h 0 81 [0]) (by decide+kernel)
def s11d4_6:=s11s 40 [0x89125c47c025c468be00e796622c7700524b50135c967d300971123b88719325c428c992c64c7bc961d63264b80107bcd41d70021a864cb12c10c992c64c254977064c963265aa4b69d804b4d5179038c992e026a92c40d912e20c5e3421c6474d30af23981b225fc085a88117ba10325ba085a87f244d1696528d27ce12a4d,0xe0cb12f6401493c6c809b2783832d525c]
set_option maxHeartbeats 0 in
theorem s11l4_6:s11L4 s11d4_6:=s11g4 (s11h 0 81 [0]) (by decide+kernel)
def s11d4_7:=s11s 40 [0xe63264b26ffcc8c64de3264b0ebec4eec68a5689b178738f793a2646e32a25e551950e72b44b8f4d0cb12da7c5fd92170ab5213520fd937a042e38085c08a8b1a9a042c6a14b085a0d5085c041171ab2042b05a842b115842e1568427041fb2744a8be24c6e32a2125345d644b3eb644b45d084e087d64e0eb08c8d421a7064b,0x1f9904a98ff5c6463173fcc8c62]
set_option maxHeartbeats 0 in
theorem s11l4_7:s11L4 s11d4_7:=s11g4 (s11h 1 81 [1]) (by decide+kernel)
def s11d4_8:=s11s 40 [0x36c2bc8e1de5564b2290ef2591488192ff07791ff06c91ff08494c3a43bc8e162e191a413864698a117a070c8e24de6864b89f17c4e8df20b991d35d912f63209534b4eb2259f4b225dc70c8d29aa2064b4d5644b6a1644b0af70c8e2233f9918c917f323188c8c992c91464c97f864ca61d2326537832659fcc8b18c17e6463,0x15f42bc8e9ba15e212630af1092c633852c470af109095319c284a91d]
set_option maxHeartbeats 0 in
theorem s11l4_8:s11L4 s11d4_8:=s11g4 (s11h 0 81 [0]) (by decide+kernel)
def s11d4_9:=s11s 40 [0xb0d923e60ab24650efe84de81b24d581e84d0ef704d701b24d7115e5c581704d38770558ad178778c193a2ac5f1522f70486558a717abf8a49383642149bb03649a3462d248cb705249d14a2064e8a31792b88192d35c38c8ed4a1c6474df38523f61092d07788492c6d4524b436a1de4b6a3109258b488492da8c5e7d215e47,0x116a1de4b0ef8b327354b5391c3be2c49654a1b2470a]
set_option maxHeartbeats 0 in
theorem s11l4_9:s11L4 s11d4_9:=s11g4 (s11h 0 81 [0]) (by decide+kernel)
def s11d4_10:=s11s 40 [0x20880fd8c188240405e0620881010818d43a210b42821881a821a396840422e354610134698c6821e040432e356410123c60468d27820519a88b49c4b4788b49645a10b445aa0b4088b4962021028cd42027124b389085a041028cd408e2496f16164f09f8435045832d180427e630427e10d46044c118cf089843508982086a,0x822e5a1410c4e0c7164e0c22e5a043a24e1011d1274c8c68d22040421a8406406]
set_option maxHeartbeats 0 in
theorem s11l4_10:s11L4 s11d4_10:=s11g4 (s11h 5 81 [0x303b9f80c01]) (by decide+kernel)
def s11d4_11:=s11s 40 [0x44865c6a3c1971a87f571684c47449c7b211f2020c63c828247c80832e41641d12b05a8a091c2d41065c820b51d12b0a09a268234197220d0e89732023465c86831d321ad4741417c4ec808310410234188220407b13a2ec5e1ce60a4e8b91b88088b92e32c2c8211725c5b8be307892c504213821c593840420a350808e086a,0x412eb8d4d562f3c1171aa2f45e2820831a850432e350]
set_option maxHeartbeats 0 in
theorem s11l4_11:s11L4 s11d4_11:=s11g4 (s11h 7 81 [0x2dfdbfc7dbfb7f1]) (by decide+kernel)
def s11d4_12:=s11s 40 [0x7207804f241044029042b2203f48563a02fc1882081064e535271820c6a0890818d4782063506b842d042912e029010d52020c3c046842b07e842b02901082203f42103a45f8f835c80c3c06e87891d6143103527086207438692188240e103073a1c2af2074385ae40e844e13a18f01fa13a1882402764043c0270b8d298e3d,0x411a1882083f431018900fd0018824010620d5a8845f04188220225e06208804f063c322010c78620883cf0310443c0d]
set_option maxHeartbeats 0 in
theorem s11l4_12:s11L4 s11d4_12:=s11g4 (s11h 3 98 [0x3f7f1]) (by decide+kernel)
def s11d4_13:=s11s 40 [0xda1ae5ab41881a8fb431035020c40a4510083543104406a8620a920b0e1881d011878620880461a18822010630b35021490c6a04188357a207a4310340f4820c41103d320310440f486206c089901882207f64103c230c80c41100a40468620a00fd0c40b2103f41480c41406121fa188212412a8620881e90c40d47a4062088,0x2a50418820882436e35028c10c6a2090c43722082430e99a81740c411009c0620880f30c40d408310085446c041882202dc310351c0c40285206010620823c3da18d43]
set_option maxHeartbeats 0 in
theorem s11l4_13:s11L4 s11d4_13:=s11g4 (s11h 10 99 [0x39ff466531eafbd]) (by decide+kernel)
def s11d4_14:=s11s 40 [0xa406b514481835a8e86835cb80011ad48810087acd4687acb86050cad18a28656c8286563008318c10468631e60ab2065cc54a47cc54a40cb985d481b08242ac8e54a41247209175274618bc2ac10621b9400915431044055820c41040939c31044660c437220c44310dc88cc1874cd46221874cd454a0830e9a0b306203a688,0x11a90aa09e1a34d21d127181d12b261d12b6a08b0f1087f4b42024c7f4e518e3e983a24e343fa5]
set_option maxHeartbeats 0 in
theorem s11l4_14:s11L4 s11d4_14:=s11g4 (s11h 9 102 [0x47f3f11fe331fe3ffab]) (by decide+kernel)
def s11d4_15:=s11s 40 [0x31a83cc40635080b70c6a043be18d422a0831a840a0863564100832084061fb3502341b72233023419101126831a8d06e4780468314441a0c515241d1a0c7804d8d0644023418522041804190460d063a135880c6a3c6831aad080c6a3ed1018d43d22031a811a90191020104686411a08d0c7404f0d06444c08d23880411a63,0x1b73459f068a194244d1438804eb25f80068d26849cb22d668b220e3431a84055820c821009154d49d220]
set_option maxHeartbeats 0 in
theorem s11l4_15:s11L4 s11d4_15:=s11g4 (s11h 12 105 [0x98cca6dfc56132984c73f1]) (by decide+kernel)
def s11d4_16:=s11s 40 [0x15cb420104488834102a4f06821636023410d008d043c023410d86822a3c343410f06820409b261a086c1008d0444023410d46820c3c1e1010d49da109c10fbc9d68404351a0940d878d0436003410b2200023411100043c21e011a08690008d2844281172e102821c69003e238d331612c4180463b42071a4a27591fc144865,0x421e693c20c18cf087c6a2d9085c1d5085c1f1084e0891010d421]
set_option maxHeartbeats 0 in
theorem s11l4_16:s11L4 s11d4_16:=s11g4 (s11h 14 81 [0x38006f67f1f01c0037a3f1f101b91f8f80dc1]) (by decide+kernel)
def s11d4_17:=s11s 40 [0x12b2d003c694220d28b0789c6941e00281173c1a5022e780130d2844281172d4648be67627760db2b082b1258805d8d569213520629349ad213521f7936d08486935d8b802d1a34da344d046ac1a670234690016268d211200d1a4008b9634800422e69046845cd20261a349359a26da1068d2007c4d1a401e10f34809821e69,0x261a08883c6821a8f1a08690eb0068d2c0f1a34801912c88]
set_option maxHeartbeats 0 in
theorem s11l4_17:s11L4 s11d4_17:=s11g4 (s11h 10 112 [0x9fd3e134f884c2673efeb]) (by decide+kernel)
def s11d4_18:=s11s 40 [0x3422e690039268d2013b4d1a401359a34935883469005b668d262600d1a4008b8409a404c11734cc3422e690015a68d27845c973045c9626e2021a89ac404354cbc10d42058c21a8f08089111782243c1a083c2780068250441e3410d078d043c003c682220d04f4780833410f000208b9e0d041173c1e1068222001a0810288,0x32e00d1a4026396401aec781370068d20232cb200d0739e0f4e346900d6268d20045e81a401e117349e]
set_option maxHeartbeats 0 in
theorem s11l4_18:s11L4 s11d4_18:=s11g4 (s11h 12 115 [0x2c2633098cd3fe7e9f119a7f1]) (by decide+kernel)
def s11d4_19:=s11s 40 [0x24418319c79823da1060c748c2432ac498238439848654c71e474d68418d314795633c5e5ba20962011a59a812c58a35083008615046162cac3e2f89c11221f1a8435b9684027c91102011a7c88b421f1a9625f13841804f904984027c8200d6a593c23b1a882c412c9ac424349ec820c6d6600b202334b200d12d9e0f1ab069,0x6120409966184865106012440980468cb30c1a32883008d204c0979542]
set_option maxHeartbeats 0 in
theorem s11l4_19:s11L4 s11d4_19:=s11g4 (s11h 4 117 [0xc9e4c66b]) (by decide+kernel)
def s11d4_20:=s11s 40 [0x4322690468644d26820f79b03acd0436300468222041a1fb348c884093660c8934402191348219125b01633469bc322592df344d1028268d39261a32e41008d204e44204971a63b191a24b20510f2cfe10f299c8962588784b96b608796411158a3498a8825a46b9269c7a4269c79a268f89823881a730633090b194c024865,0x1a19a2c844b03469602e668d2322589a086449a3223de4d0eb19126b0]
set_option maxHeartbeats 0 in
theorem s11l4_20:s11L4 s11d4_20:=s11g4 (s11h 5 97 [0x1c11f8fa7f1]) (by decide+kernel)
def s11d4_21:=s11s 40 [0x6824068a204574d14348699f193711209a34e23427278c4693c4f18811a34a32cc3465988c668d208d04b9a881411a34880ab0469022011a175442c69a2c9a4ef269f89a2684982345102202dcd1a49ccd14389a1992c8bb8234698d51e9a1392e629868d2d223d2ad344d046875cd232a08d1a581a1fb3482343f669343f64d,0x2df084e087e64e10107ecd5302323508173086a0ab0468cbb011a349a1a12685b9a2]
set_option maxHeartbeats 0 in
theorem s11l4_21:s11L4 s11d4_21:=s11g4 (s11h 14 113 [0x24da603d007a00f201e403c126d301e003c007700ee1]) (by decide+kernel)
def s11d4_22:=s11s 40 [0x4858cb9012432e44810265c9312197208049102627908f904bcaa11390418cb7f211f20814131e41912a898e4486520dc890ca16a5be470b510282630b51912ac6f8bc446e92e30c896720810131881417c6ac82013e4105a8804f90420405f1aa36c5f1b237111ae4b343081258869f2596fa426a43f32688483f6690ebc847,0x81414869131191269068c893722339553cf211f20f891d63f20831e4]
set_option maxHeartbeats 0 in
theorem s11l4_22:s11L4 s11d4_22:=s11g4 (s11h 0 81 [0]) (by decide+kernel)
def s11d4_23:=s11s 40 [0x8825920881393508042726a0ab0490ca15690aa5120929c468521342dd2134a24545902e812434ba0ad48690b92890cb8921634b5d9448658e31ba32cc486546548551015609220440217548884ef484d3f1484d1016e90d25122a0814088a82486998e921a424dd2438e248102698e1178222b5c696ab104b487164d141484d,0x751ce5a1008604d4b22e896202ddb18dafc5ed7a2f1d51392e086bd25c72]
set_option maxHeartbeats 0 in
theorem s11l4_23:s11L4 s11d4_23:=s11g4 (s11h 5 119 [0x580f601ec131]) (by decide+kernel)
def s11d4_24:=s11s 40 [0x50598405598f3081753527a84991c404982097410798809735088f1258846925a748809331879880933187988406310088c4d49de1b6473f1093238d086d91c404985b98c405b85598c405bb619a840d0aa31880b740630d31045e6315d1df25c778bdb045e21b049622a2ba4b8edf84bf91d64b591f84b111d24b1034e3026a,0x7261024709312f08132a7c84991e3cc5e726588e12625e58ca9ee126471071a12e6a1012671a6310156085d]
set_option maxHeartbeats 0 in
theorem s11l4_24:s11L4 s11d4_24:=s11g4 (s11h 1 123 [1]) (by decide+kernel)
def s11d4_25:=s11s 40 [0x82785a66904f070444480820c63051fe18d409e23686440278d8a6a45f1210c6a8fd0c4b05d831a8accc5c8f1f63704f02051a209b63e4ab1ee4da5504f09b4d24da10b8f08b4b2089b496009b4b20a10639a81427869593084e5930038d211a28656135ec4e135584b089fa5c0430e185220c2359553ece4c8f1ea2fec25e5c,0x7e9369544642348ff835ca60bf4831c838de4146ed8e62e479031b]
set_option maxHeartbeats 0 in
theorem s11l4_25:s11L4 s11d4_25:=s11g4 (s11h 2 124 [0x33f1]) (by decide+kernel)
def s11d4_26:=s11s 40 [0xde18d43d224218d4d1e18960823430c4a08484104686410d38468631822b508d0c821a90411a190411211a18c63520831a87a4234318d184234318c3f47a4318c3f48b431c6424312c234954318cf04686318f4865c6a901845cf08c21971a81046865c820fd041972083f430c5c902550cb8d40835641a4acc2348e4da11a55,0x1c20831441022b70c6a04e241a643c5e3d211a470fd1e92387e916954f48086a3c11a47048db20322014868635485820c631e946f0c6a048]
set_option maxHeartbeats 0 in
theorem s11l4_26:s11L4 s11d4_26:=s11g4 (s11h 7 91 [0x3e806500c8018c03497d]) (by decide+kernel)
def s11d4_27:=s11s 40 [0x25b66862d4898ec23659684dc20635364842d095862d06bf62d06b84a06a3c1ae10d5691bc31a8ac4312cf180c63b41031a835c21635020d7086a0d70830f1e059c8e1aa246550b90d523820d51469f01aa473ed6c18c60831079a834ce548e69a58965662ce472b30d52386aa38954e54b11e444e548e16e18534c661e57255,0x1410c28d4601065c824c0832e4127f86146a3970c56043d6b8d47bb063510586]
set_option maxHeartbeats 0 in
theorem s11l4_27:s11L4 s11d4_27:=s11g4 (s11h 3 125 [0x9c9591]) (by decide+kernel)
def s11d4_28:=s11s 40 [0x8c2ac30c49991a4312e4546e16e15618c6d9e16e18d418685518c2dd006318698622f3188a8d3863505b84d86350ae84d86350ae8b392c2e459c8e17e2ce530b76c18c6576142531670a129da1210c6a3150c4b300830c4a08484c020c821a73018c660106399410d49804190411260318ed180c634d68318cb74312ed065c6a,0x5011e85da8096540476176b0b29921560832082ac1061d341660ab0c630523218c608348b9a848539c31a82acc4431]
set_option maxHeartbeats 0 in
theorem s11l4_28:s11L4 s11d4_28:=s11g4 (s11h 3 125 [0x131feb]) (by decide+kernel)
def s11d4_29:=s11s 40 [0x35040f73193502081ee6a6d5c8166634730b3086a0b359b2cacd8ed66c7a16748c18c2cdb4cb216648e10d4782cc21a82cc10435059a809642cd6165664208d9b246c7a08208d9b0f0411b3602842366c843922366c6d31eacb95e85d9951cc2ec21b16547a176b2a595951dd230176650bb6d12c820bb086c3c17610d8da23b,0x6d91dc8f8f8925612c0422493536b84687b98d674207b9aa4747748c07b98cf040f7]
set_option maxHeartbeats 0 in
theorem s11l4_29:s11L4 s11d4_29:=s11g4 (s11h 0 81 [0]) (by decide+kernel)
def s11d4_30:=s11s 40 [0x73c04337811d0866881aa10e9e053c219821cd9380040f1353708427046df271eec4e507364e00a03c4d469e3849cd2a061165934f39125c918ed40c27cb32423df03164718b09129f815f238488af94d40c7a3849cb1a45ac716348d5801c695031d9cf0007207c2c259fa842736e842736d8f5b6c7708974b508b84b4db23d,0x15f8025840f1270d584270439d27780850cc]
set_option maxHeartbeats 0 in
theorem s11l4_30:s11L4 s11d4_30:=s11g4 (s11h 2 127 [0x26b]) (by decide+kernel)
def s11d4_31:=s11s 40 [0x192587892cafc22c961232624b573091259a69cf92c24567cb457e1224b2bf28473857e472bf184b08734d25b738bcc07891cc1ce91cafcc11cd34c14cafd311db95311c21d304598c21d304898c02b992db8fb13849c3c49725e2f0e7a04e16b0f125c968be4ac5f2522f92717c928bca1cd91c0140f1319c39b239c001e263,0x9f181e2691511858d2182303c4d250607898ce0c0f13]
set_option maxHeartbeats 0 in
theorem s11l4_31:s11L4 s11d4_31:=s11g4 (s11h 1 127 [1]) (by decide+kernel)
def s11d4_32:=s11s 40 [0xbb497c972923b3f9085a9470f1238d5ca29386ae50c966a3d89d2822f93f1e8dc87892dbac5249d27a2f3f7149270db87892fc0a493a4ec762a2dce4b1511392c6a1ab275258a887892c6ac54496dd2508e5022c3c4c616e1224793909123848940f13185b86091e4dca11c2dca4c8e524d48e524cc8eb42e88edd22fc41e24b,0x1e111086a0040610f00011019a444410435101842e055ad191d]
set_option maxHeartbeats 0 in
theorem s11l4_32:s11L4 s11d4_32:=s11g4 (s11h 4 129 [0x4c73f1]) (by decide+kernel)
def s11d4_33:=s11s 40 [0x5fa118e55e112cf13892cf42086a5a7085a504e25a044e24b050821ab20e491c02d28e348e4ac25caa8bc142c06a6f1085a9531d9d0842d06ae8087495117ca78f85a6168351c010b4240d5421635160842c6a3c2fe10d411bbcb46010bf98c10bf84351198220334ca68f4c0888231982772a803c406690129659006a640669,0x142097356c0508d22d30b71a517c5a611a656c5f2b2370]
set_option maxHeartbeats 0 in
theorem s11l4_33:s11L4 s11d4_33:=s11g4 (s11h 5 130 [0x1a7e3e331]) (by decide+kernel)
def s11d4_34:=s11s 40 [0xb60e5078c43941e142c2c6a04a161a800e6f534a3aac25b798f8128291e5754148e09c0a34da30474d688e7820a355a1c88d20871c51a6d181c654d68719422c2e28585c3c3820a44021c105220c2c2a981ca0e89801e1c814c0161c53001c11209800e50904c0010e40a658554c3821d0f2c259e1c10d411616942c2d02584b,0x5ab08565a90856b43821a822c2c6a041161a]
set_option maxHeartbeats 0 in
theorem s11l4_34:s11L4 s11d4_34:=s11g4 (s11h 10 131 [0x4c4271fc671fc262131]) (by decide+kernel)
def s11d4_35:=s11s 40 [0x81161e0f042713518dac259e28f25875ac258fca82d0e12b2d0ec8e507850b281a8f28586a043f24b043bb1a868c0021c810038684d200a9c71a412cdc69cc0961a42c5612c225612f62c2c825928d27012c349c40b0e389616411d192ed2c25821c1372233021c11101123821a810e0929107010e0888383822a4802084e26a,0x1c3c382220e0e09e9201164a3c1c08b0f011650351e08b0d479e0e08887]
set_option maxHeartbeats 0 in
theorem s11l4_35:s11L4 s11d4_35:=s11g4 (s11h 10 81 [0x102240438088010c02240440087010c1]) (by decide+kernel)
def s11d4_36:=s11s 40 [0xb281b0f28586c00a1616440e50b0b220f0fc92cf0eec6a0ad584b96958539675853965584b6fb585a6f9585a963584b961584b95f584b5ab58535a958533fb585a25b585acc7961a465d612c7fd616bb2c2d09bac25873ac2d0d6ac2d1e5928d270f2c349c9cb0e278e8c96dee10b598f0e08881371c10d410a54b4787049488,0xe5018a6c1ca2c2a480a28e507850b0b1b0128586c50]
set_option maxHeartbeats 0 in
theorem s11l4_36:s11L4 s11d4_36:=s11g4 (s11h 3 138 [0x7dfc7f]) (by decide+kernel)
def s11d4_37:=s11s 40 [0x6b43cb0d2d272c38da1cb0d210a54b83827a2c880831c10b222d0e08680168704445a1c10d83820629b020c7045490683827a48045858d80822c360458a8f0d022c3c045940d87822c360008b0b2207045859111822c3c5a1c10d255a0071a585a1c690051e58d23f2a0b8384acb8394582c889c394164400b4394222d0e506c,0x2d5ac2aad4ac2a8ffac2e76585c0e7585c1ad585c016961a6d2c26ac0c52]
set_option maxHeartbeats 0 in
theorem s11l4_37:s11L4 s11d4_37:=s11g4 (s11h 8 139 [0x662338fe13198c7f]) (by decide+kernel)
def s11d4_38:=s11s 40 [0x11d39383ace9c9c78e9c9c2563ecc15638ca1e79871a43cc71c960870e79a76022e334822e3258c582406318b15d2582402be6315d15f25801f92c69003bb1644001c7fa690052a58d20070739644154801c69b43ac1a6d4e1c690038e58d2007e551c4014aaa38801cb5a6900389e4e20071d29a5a0258696fb585c6f9585c,0x4ac516821d30050823c614198c2818744c0141641040c5275e12b2d0016334a11179408b9e]
set_option maxHeartbeats 0 in
theorem s11l4_38:s11L4 s11d4_38:=s11g4 (s11h 8 133 [0x4e53f811c0234046008e011a1]) (by decide+kernel)
def s11d4_39:=s11s 40 [0xb2714b895939d095969c0959704ae8138f0959384afd15882d413900e813a709595940ed95a72019584acb13941fe938ac54138109593942d893942009704ad515945854590428aa0b1a941ff939413c95a728e474001daa0b2210095958c025066a461419942d793941719680281f3354e51c0e425630b96940c36281818a6c,0x1bf42138c6fb13a5ac5eb66109c8b22565a19712]
set_option maxHeartbeats 0 in
theorem s11l4_39:s11L4 s11d4_39:=s11g4 (s11h 6 143 [0x1d909a4c26b31]) (by decide+kernel)
def s11d4_40:=s11s 40 [0x6b8b48b210b44d61171a8f6408b90416a7822e4110685a80088216308b8d42637821ab25e08720b5bc10e478d045c880026268222083401a08880190d044805a803411216822e35640940cc7b2043305a84a0660b53c10cc16a00216417e0940cc7bf043307484a0660e93c10cc5a223a475b51b9e6ff086a04f821a8f3e086a,0x96d084e14b0940d47852c21a852c27a3906a84a06c3c1aa10d81aa13d1d2706a843a1e084f66a13708b8d425]
set_option maxHeartbeats 0 in
theorem s11l4_40:s11L4 s11d4_40:=s11g4 (s11h 21 144 [0x464fca1909a091984ca629fc26334fe7e53f9f9584d148c7f]) (by decide+kernel)
def s11d4_41:=s11s 40 [0x633260410cc9810414824d48219821d30433045b72d04703271d48427045af277c0940d47be04353a0940d479d04353a09e8e411c049c0020f99a8f04e06a3c1fe10d411014b56820c36041818a6c1370828d478c0414824c7820a41043a60011056820a35180940cc78c0433260940cc98f0433260010b209304187496f084e,0x180858cc60104333a3010e46022a39180410520a91808660873010cc9821]
set_option maxHeartbeats 0 in
theorem s11l4_41:s11L4 s11d4_41:=s11g4 (s11h 12 148 [0x948cc948c7f099090984e3f9091]) (by decide+kernel)
def s11d4_42:=s11s 40 [0x1636043fd2715484273a0410d4562109c09c04360209c0d4116ec9c11c149c8ee109c116c49dd0250361ee810d8e0250361e7010d8e027a3a4e7010e8e822a393808a8e810611516415a08a8d410ffc9cb72109c116b49c109e4ad88216353409e8b209a4e085904d2d0435000ed08591010eacb881c043a042e52b04484146a,0x95f02d095f22e10584270470727041db2b3a0858d4e02]
set_option maxHeartbeats 0 in
theorem s11l4_42:s11L4 s11d4_42:=s11g4 (s11h 4 150 [0x54de6131]) (by decide+kernel)
def s11d4_43:=s11s 40 [0xd841a6821b321a08740b53410e9f82163302fc10cc1abf821d3f049474119fc10cc48bf821983a4216330748208660e911908662450e908661198010d448b0021abf4008720e98010e410eb4b47824b89a9d0431d353a1a7086a1977410d452ee821a865dc043614bb8086c74e021e0a5d00c9c26e1381a84acd5c9c26e2564e,0xc80822e41098e4086620dc810cc16a10b1982d41043305a8208b90416a26210cc41a16a10cc08d045c881313410]
set_option maxHeartbeats 0 in
theorem s11l4_43:s11L4 s11d4_43:=s11g4 (s11h 10 151 [0xa62531994c63f1f5c7f]) (by decide+kernel)
def s11d4_44:=s11s 40 [0xb210d8b7a1aa10d81aa103dcf02961aa10f0125e49d2ee109c1aa107dce85a210a198e168843316888e84330a784125390a7841473a02084f66a14f08a8b20853c2e4219824ba958b4453c219a5cc21596d47cb6a10ac1aa107d4e863e10b1a8504104350a0845c6a08908b8d48aeb8b59021633640410cc2979021cb2045472,0x1ac8411b360a58411b3c06a840d13a06786a843a06a842c6c041aa10d81aa1151d1006a843a06a8494740d56c10e81aa6]
set_option maxHeartbeats 0 in
theorem s11l4_44:s11L4 s11d4_44:=s11g4 (s11h 10 111 [0x27804e809d0138026c04d808101340264b]) (by decide+kernel)
def s11d4_45:=s11s 40 [0xa10d41a6e821a8213e938a9c213be049478083e64e0b90850cc7020929c8e041473a020ff086a3811516411cf810f0702e42198206597020659582050963508e841253908e841473a34984274be842708e8454590417223a10cc6b2103dcd4296125ecd4296b1e10d429610b1a852c104350a584547214b359086a5bd14b086a,0x106849c16e109c10a2a2c82086064ef8111e4d5f0c8421abe042c6a05f021a82b7e0435069fc086a7415]
set_option maxHeartbeats 0 in
theorem s11l4_45:s11L4 s11d4_45:=s11g4 (s11h 10 156 [0x5080a11899f22050009f0813e1]) (by decide+kernel)
def s11d4_46:=s11s 40 [0x97627180e72b260030b2053762b260168c610e9800c40a83842d049832d0558208661a30410cce16082199c2410433055842b0d1842b385842b384842b740858d80ba0436058f4086c10de810d8162e021b0435c04367408a8f0d03cc21a83cc213821d2939a740878681151641040f52d040f52b4c0842b4bf842b042824a72,0x752d88f68284976b112da5a18693dd851a8176146a3ce051a6]
set_option maxHeartbeats 0 in
theorem s11l4_46:s11L4 s11d4_46:=s11g4 (s11h 3 135 [0x2981281]) (by decide+kernel)
def s11d4_47:=s11s 40 [0x447089279239e27923802792c63044f247b5c89bc83149bc8ffc9a28bc8aa0392a2c8101683b4d3683b49a00eacb1a482d011cb96811cb94b11caa5011f90c6955c0c6954ea6711c687d11c00d0aa319d4a023869b8791e627e12fe4c392cf17192cc84b8c96e1ae896015d49730a2f3d3b818ed7025ce05c0c63b637b41fe4b,0x562a88e01c2a2c811457055b428a4b5b9f]
set_option maxHeartbeats 0 in
theorem s11l4_47:s11L4 s11d4_47:=s11g4 (s11h 3 149 [0x81421]) (by decide+kernel)
def s11d4_48:=s11s 40 [0xad270ed9ab91c4dc76c8e26f3b818c39c76cac35a3b6569c35bc0e5386b791d076e811cf0ed91c82e711cff7d11c76cb11caa6711ed4c6939c4dc448f6bb13ad07393845417635158fa23cc58bc10ed91e72dd91fb06293839c3149c8ef388e21a5ca47b5d09ab7fd09b69c135c0629356fdc13482d511c01feaa31954805463,0x1d876cac26fd89c417e88e417c0964161ce4e20b1]
set_option maxHeartbeats 0 in
theorem s11l4_48:s11L4 s11d4_48:=s11g4 (s11h 2 113 [0x11a1]) (by decide+kernel)
def s11d4_49:=s11s 40 [0x823a614123a61172adac847c8b0aa16b688e16ab0aa09c3e34870827c6a0581f1aa6446e99715f1c93fcc11cc27e954e5c111ce5c61553fdf13812e19391ed615501d6155c5fb1393cfb139707b13a63c7c79d38349058ff939c57b138f08af635105f6271e75d8d479c76363aede8e4e3b7a3a0cb8ed91ca5c76c8e3fe3b656,0x99c648e6017031a62dd23a3e82238a09]
set_option maxHeartbeats 0 in
theorem s11l4_49:s11L4 s11d4_49:=s11g4 (s11h 1 117 [1]) (by decide+kernel)
def s11d4_50:=s11s 40 [0xca6012c31d2303fe66a463b19a91872131d230b0ca10e616194c0270290262a608e60a54aa28a60118e918706530e3e474c342474d6b818d30c0c532a6b430ca9961632a604b0ca9ad0c31a604b0c69a92c32843a60e733043a610931843a658654d69118d338e91d302702902987e4aa62a988e9ad2031b8da623843a6e465,0x182a72398041fe63723179805d85208c0c0c532da3030ca61616329804b]
set_option maxHeartbeats 0 in
theorem s11l4_50:s11L4 s11d4_50:=s11g4 (s11h 4 162 [0x67e2131]) (by decide+kernel)
def s11d4_51:=s11s 40 [0xf923e250b25e60ab18651a118a8c634e3f24b5c928479951bda0ab238d1da23da04e0d369c0a3482703f269043f228d2e4ae09a62bc89a62a1da4d0481c0a40aba85f92c2fdbccb53263096812b0a675eb0a6646b096902b096a12b096232b097f9614c3a5614c68c10c1481b43371a4a9c60a34ae39823a3f98046330e4647,0x2ee5ba4b9991f39390892d42c8449732e3b38b96470b7]
set_option maxHeartbeats 0 in
theorem s11l4_51:s11L4 s11d4_51:=s11g4 (s11h 9 136 [0x5200a3011c028804700a4081481]) (by decide+kernel)
def s11d4_52:=s11s 40 [0x4715d22f23cd490992c57484c9634e4f2479a71f3a15d546315d18125cd28ec2dc32c8e2ba1964772d284772f744772d1785b85f91e68c2fc8f342508e1a6e82fcc61a6906472b1e04b05db81a8d6fb138b9cb948e55283818e67d011dcac32c8ee52196470cb99d23ccd86591ce39591dca5b11c2dc2848e5ba2724b6bfc44b,0x26485b91c2dc48c8e16e45e470b79ab2385b84291c3842dc8e2bae62]
set_option maxHeartbeats 0 in
theorem s11l4_52:s11L4 s11d4_52:=s11g4 (s11h 1 125 [11]) (by decide+kernel)
def s11d4_53:=s11s 20 [0x271476157386479c10ab238bacdf9382ac5d4624cc156a1a479bd17cdd8fa6e45f36e3d9b51787987a91c54c217719730cd8429966cc7d3622f9af1ecd68bcb0c5249c16ee6647]
set_option maxHeartbeats 0 in
theorem s11l4_53:s11L4 s11d4_53:=s11g4 (s11h 0 81 [0]) (by decide+kernel)
def s11_d_4:=(((((s11d4_0++(s11d4_1++s11d4_2))++(s11d4_3++(s11d4_4++s11d4_5)))++((s11d4_6++(s11d4_7++s11d4_8))++((s11d4_9++s11d4_10)++(s11d4_11++s11d4_12))))++(((s11d4_13++(s11d4_14++s11d4_15))++((s11d4_16++s11d4_17)++(s11d4_18++s11d4_19)))++((s11d4_20++(s11d4_21++s11d4_22))++((s11d4_23++s11d4_24)++(s11d4_25++s11d4_26)))))++((((s11d4_27++(s11d4_28++s11d4_29))++(s11d4_30++(s11d4_31++s11d4_32)))++((s11d4_33++(s11d4_34++s11d4_35))++((s11d4_36++s11d4_37)++(s11d4_38++s11d4_39))))++(((s11d4_40++(s11d4_41++s11d4_42))++((s11d4_43++s11d4_44)++(s11d4_45++s11d4_46)))++((s11d4_47++(s11d4_48++s11d4_49))++((s11d4_50++s11d4_51)++(s11d4_52++s11d4_53))))))
theorem s11_l_4:s11L4 s11_d_4:=(LA (LA (LA (LA (LA s11l4_0 (LA s11l4_1 s11l4_2)) (LA s11l4_3 (LA s11l4_4 s11l4_5))) (LA (LA s11l4_6 (LA s11l4_7 s11l4_8)) (LA (LA s11l4_9 s11l4_10) (LA s11l4_11 s11l4_12)))) (LA (LA (LA s11l4_13 (LA s11l4_14 s11l4_15)) (LA (LA s11l4_16 s11l4_17) (LA s11l4_18 s11l4_19))) (LA (LA s11l4_20 (LA s11l4_21 s11l4_22)) (LA (LA s11l4_23 s11l4_24) (LA s11l4_25 s11l4_26))))) (LA (LA (LA (LA s11l4_27 (LA s11l4_28 s11l4_29)) (LA s11l4_30 (LA s11l4_31 s11l4_32))) (LA (LA s11l4_33 (LA s11l4_34 s11l4_35)) (LA (LA s11l4_36 s11l4_37) (LA s11l4_38 s11l4_39)))) (LA (LA (LA s11l4_40 (LA s11l4_41 s11l4_42)) (LA (LA s11l4_43 s11l4_44) (LA s11l4_45 s11l4_46))) (LA (LA s11l4_47 (LA s11l4_48 s11l4_49)) (LA (LA s11l4_50 s11l4_51) (LA s11l4_52 s11l4_53))))))
def s11_x_4:=toC16 s11_d_4
abbrev s11L5:=LevelN true s11_T 5
theorem s11g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 4 81 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s11_PM s11_QM s11_C16 s11_x_4 Wp hs=true):s11L5 Wp:=levelStep_fast (nx:=s11_x_4) hs s11_cfg s11_l_4 rfl h
def s11d5_0:=s11s 40 [0xc7abc1828cf57858c31baf020c6abc0831baf06447abc8031e8d062f5e0c30f57830a3d00bc18f5787063d38205d097205e2e91fec205d35d1f820c40d40831037062030f4003103d480c40f8f08179e06207c0818bc13a1881e812e27865c5e8c2024f8c089f18217a3062f04205e8c1881e8112206e257081b88562f40205e,0x2f480c7abc1ab1eaf3c0]
set_option maxHeartbeats 0 in
theorem s11l5_0:s11L5 s11d5_0:=s11g5 (s11h 39 81 [0x1c4718fce38f1f2fe38e2388fee134ff1f4fc7ebf738e75c7fa3dae3afdafefd]) (by decide+kernel)
def s11d5_1:=s11s 40 [0x2e3cde0a72dde16d2dde0430d77858c51aef1829de305bbcf8b57810a35de1828f378c15ef3e2f003d78d77ac16e75e2d80bc2c66b0068b202f1a3cde085a017821e805e046b0068ba02f0c3cde085ebc2c638d778294b77810e35de1630c6abc18ec4f57902c31eaf06287abcd831eaf065c7abc6831eaf063863d5e0c29a7a,0x2f02346bbc2c630d778a0c3cde6c30f3786]
set_option maxHeartbeats 0 in
theorem s11l5_1:s11L5 s11d5_1:=s11g5 (s11h 77 89 [0x1bf97f1998e13e8cc62536e7ff78c427d298cede3168e7ff78c4719bcc7118ff498d6defe1f1ac661fe8d7f1e8d7f11b7f198c4675fdb5fa2b1c70fd26af8eb5f447]) (by decide+kernel)
def s11d5_2:=s11s 40 [0x3085ebc12e7627abc81676273bc81650e77932cb68b378b779cd4b62a378b77858d71af25e29e4bc5bbc2c668d778d143cde35f2dde40b4473bce0b77825cb57825d11eaf04b97af203b139ecbc5bbc8111cef2028734cb1fa2c8fef7c2dde745b7351f8a88fef05096f15e2d8b1ae27de04b8d792f15c11a279a285d163344f,0x8d0c32bc82552780041866b0c]
set_option maxHeartbeats 0 in
theorem s11l5_2:s11L5 s11d5_2:=s11g5 (s11h 63 89 [0x301e003b807774603b007676bbbda384c7680e88fc6301cc1f80eae80dc180ea01c0d39fbc7fa4c7cfdded58e3b407467e301cc20393b1f01c5d01ac039060389a0383de2dfcbf8ff1]) (by decide+kernel)
def s11d5_3:=s11s 40 [0xbd0038f2e723f0bd0a52bae686196dcdc30cb6186b9e50e611a1865308d0c32dc80c3255359b086196dc06196f606196d00619439ba0c32dae68ff106196dcdc7e14e1865b3018653301865b0418628d66030cae00f0619ac30ec16e706196c30c21680061843d06185296e106196830c95451ac006192a9ac1482782901866b,0x99a3f0bd305773b1f85ed82b85ece2b85e842f05e8e28750]
set_option maxHeartbeats 0 in
theorem s11l5_3:s11L5 s11d5_3:=s11g5 (s11h 41 120 [0x388e3b46d184c7a3b4768e319cc27d18dbc7198e3d29f44718f45dfa3d]) (by decide+kernel)
def s11d5_4:=s11s 40 [0x8619c2f430461d42f5cf4ae17a08519c2f460a3aa668dc2f5334ae17a00f19c2f5cecae17a00119c2f400c3a85e842b05e8008760bd0438ce17a0071c42f400e3a85eb9c95e725115c2f5c15d028895d04e395c2f7615d43ca15c2f7e15c2f5d15c2f4284ae17b88ae18230ba17a5061d42f5b0c3ab9e8fc2f429cae17a2da57,0x1c2ca75842ca56165085e842ca5e50f5112b85e93a95c2f4544ae17a0]
set_option maxHeartbeats 0 in
theorem s11l5_4:s11L5 s11d5_4:=s11g5 (s11h 47 128 [0x358c5a31dcc27d998c474994c6f3099cda253898f7ab299cc6b6887c62b1da38ed18c47]) (by decide+kernel)
def s11d5_5:=s11s 40 [0x4b4dd704b49c4ae0969b84b4414bc15e25a5e12dac5e12d645e6025a5e8025a5e2425aba26e7034a4fd834a4f4034a50cee86949f886949e14e34a4f3034a473034a4f1a5b04f9c34a4f1a5084e0034a10dc34a14a4f8434a4e042ca30ce08594519c59460a3a803c2ca670008594ce0059461d4594215800b2843b021c2ca67,0x96ae893a7444b4bc25b39e5e73f12d2f096ce697a72c4b4bc25aaee5e0448]
set_option maxHeartbeats 0 in
theorem s11l5_5:s11L5 s11d5_5:=s11g5 (s11h 38 141 [0x4b33f1c09567e38128024dffe381241c7ce38edcfc76f02443f6bf6b8e3e8811e18120e8120e811e1]) (by decide+kernel)
def s11d5_6:=s11s 40 [0x20bc47e1465e2550364dc4c350bc2df50bc4aa0819b893a0978154ac6e119a958ddfaa563b074d4ac767952b1f063c7c31f58bd72a56377e2550ec4863cbc4974cbc0a0543740a888f4820543d40207a86eb902a1ba054ac7a2444e5e815061e890f6978040a87a243965e0425a4e12d445e4025a5e12d285e12d185e0025a5e,0x447e18dc47e1861e8011f863d11f8639788fc534bc47f]
set_option maxHeartbeats 0 in
theorem s11l5_6:s11L5 s11d5_6:=s11g5 (s11h 48 151 [0x67eeb5e72b23932b223309b4c6e6d37987d61e2bce21eb4984c66253b987894c26b0f884c426238e7e3e7]) (by decide+kernel)
def s11d5_7:=s11s 40 [0x18b43da1861e81540c31143da18bc0aa06148aa81860a4c18a818ec00f540c8a1cb0c5a0039618f40035ea1e8002a8191402a0618981cb0c5e043aa06454e9862f029150322a4540c31315023431d81540d5915faa063b0c7862f027950dcf2a0c3e3c1d50f8f0217813ca81914f2a06189805503051a29e540a33e0223f0c6a,0xf95031e9d540c7a2270c5ea818284f58aa063d543072f192d42f540c506261b540c31303da]
set_option maxHeartbeats 0 in
theorem s11l5_7:s11L5 s11d5_7:=s11g5 (s11h 76 170 [0x284c7e063a3f032406400c7017202c006300c507818a0310061bb1f030806180c2016ccfe05fba06080c07bf40bf017c02f805e00bd740bc01762fe05900b8740ba5998f8816e102e405c00b753902d8205a80b44bc0b30168a7205980b25702c805893e9fc0ae016002bc0570265fc0ae47cbf815a1]) (by decide+kernel)
def s11d5_8:=s11s 40 [0xac5e1b3144f300aa19cc5418753411b9a0982b9a08fc13ea86e7ce865eed50bcbaa3f003664f055021baa04ac7c3d5021baa04187c043964f1cb695279e1cb278e5842f0d98e278e2272e803c3aa2240545879003aa044c001c39679000875444d4585d1d5021f27547e0a15437421c9a86e84af25e1b30c4a1b30c4e40d0c5e,0x5af50bcbae3f18f185e043da4f1ed]
set_option maxHeartbeats 0 in
theorem s11l5_8:s11L5 s11d5_8:=s11g5 (s11h 97 187 [0xa06800c301a4813426de06980c201a2a32303480689af3f7d290340b25f4c19a723032c067840ca2c96531a6e4d7033cce43e06700cd2d96935f3e0cd996b35fc5deb8182ae05fabd7e819609819a6b2afe948198f7eda69c819a03311fdbcf7f77e9c81947120659bff69d6cb990328ea6e4ae95f23369d4f2606300c4017a1,0xc52490310069b]) (by decide+kernel)
def s11d5_9:=s11s 40 [0xf82440dc48804f9f01120c41157031037400c40f449e103e4c2440dc20112208a244121f0904d978275916c9602f5c5c4fc848af1ae13e3322dc6805b2410bd3c23fa839e5e0979df2f289ae795d028995e7747e81a7625740d445740d2857a83025e4044e579db1fb4b8fea09c97a7647e55f50bc1f33ae5e1b3184f227185d,0x806c93c808193ff102b]
set_option maxHeartbeats 0 in
theorem s11l5_9:s11L5 s11d5_9:=s11g5 (s11h 21 199 [0x2b81a803552f03549eb81a8ed70350da72d181928f35246331]) (by decide+kernel)
def s11d5_10:=s11s 40 [0x24881d85cc9103707592206e8040b1b8140206e804111e9040207a8040b54dd0081c81ba010095375c8040dd008563d12207206e2415a40dc42b4a3e402128f848bac81f0e122059187101220943848804aa30e120af20943842b1f0e40207c2444e40f90080c3d1e2440dc020103d1240f206e8013a40f42024881ba340207a,0x2452158ddf88563b07490ac767842b1f02562f10ac12a6eb842b1b8464910377e2440ec1d]
set_option maxHeartbeats 0 in
theorem s11l5_10:s11L5 s11d5_10:=s11g5 (s11h 27 153 [0x3a06f00d701ba03715fa06e80dc01a8e81b6ae06d80d701b4035806c80d801b2036006b80d401ac0358331]) (by decide+kernel)
def s11d5_11:=s11s 40 [0x1ad07c100890645080cc8f421f17842c9103e2ed902f2ec902f120ef206e2440364dc08910dc8ccc0891046662440f81624881b898481785bc8178938207c247665e0892440dc40c9cbc82640bdb09103e0b492206e244040cdd7080829b90449103728a92206e2440424f436a4881eae057903710ac58dc088563708c90ac6e,0x22e0c35c2185b246861e4008b86b0108b60091a3cc2d05e110341e89]
set_option maxHeartbeats 0 in
theorem s11l5_11:s11L5 s11d5_11:=s11g5 (s11h 16 222 [0x1368c63e21311d26b369f6b8d7]) (by decide+kernel)
def s11d5_12:=s11s 40 [0x264035c00e52d849c02d888040e6b80e8a5b100a01ac45c806b044921b495c486d4820a5d0af485d48c8ba492323c928090f24b0243e4c2490da20112488948b8bac121744246479b8909e91916e0242db0b84f60c8b6c2016c112346d2570d1b4d0829742bcd174d322e9a7432ecc2468da2011234896068ba20d323cdc344f,0xc2613d808046b1010bc2]
set_option maxHeartbeats 0 in
theorem s11l5_12:s11L5 s11d5_12:=s11g5 (s11h 26 225 [0xebbbdcc27dae2472ad3ad6b34f5c4949cd63198ac8251]) (by decide+kernel)
def s11d5_13:=s11s 40 [0x149174406c92c4120d935880d927a688bc426893c408193c926893c84c7e22a3f107ca5b104ae5b9e31f8bb8fc415596c8a4416ff122bcc5c4f100971af2082bb00eb27b0044f6010bc0a113e10e493e64227880508d772113c402ac6b11f8ae2263235b20e52d849b22d88173646b10f991ea632278804c8d622e3235d6645b,0x91769748]
set_option maxHeartbeats 0 in
theorem s11l5_13:s11L5 s11d5_13:=s11g5 (s11h 42 231 [0x3b429389bb81ea03ac5389bb81e04e39cc0ef01e8ec7c0f3766607a00f30b6bbbd7ed71e5e07925e07900f101e2ec4c0f001de1]) (by decide+kernel)
def s11d5_14:=s11s 40 [0xba48c34ba09f13df0c2d807c5bb8f89e09f0635b00418d6089483692b920da4a413f9b494808d3a87e92907590af25db9209e4a40c3c802520f248234ae089480c890449e1b495c786d24f191e603c2c9280f0f249e043e5c784f78c8b701e16c11278191299e2f2499e4f1099e4f2991f8b78fc916c97491159767947e3c63f,0x535916c8c47e48c3c]
set_option maxHeartbeats 0 in
theorem s11l5_14:s11L5 s11d5_14:=s11g5 (s11h 29 234 [0xb9c7ee6ee9fe81f077e07c03e07ba5e1f03dc4b2f7b03d81f4e07b3b5cb487d3f88c7]) (by decide+kernel)
def s11d5_15:=s11s 40 [0x2cafe1913c22d916c245916e7b47e4223ff0c09f10217a004596e7ac7e482bc27cea13f58bb0027cba4826c27cf815e13e570c1ac5d801825df048a19c9060943a860d925920c1b26b0c1b24f2570c5b09b0c5e1811f914862dcf48fc5cc33235aeeb22d820cc8d7703323580b818d618ec8b70031cb73ce3f245225d0d5245d,0x24e8e4f9f11fcf78fc2bc2]
set_option maxHeartbeats 0 in
theorem s11l5_15:s11L5 s11d5_15:=s11g5 (s11h 9 81 [0x3e807cabf6b8c0e001c01]) (by decide+kernel)
def s11d5_16:=s11s 40 [0x8010b602e28370050c8f4020283d0778e278e0d9278b4921c6b9f91f8e1092d8e09f2ecfb8fc8a4716d8021c6b28f1f8e085e2eb1c5d004871644801cc8f249617405c1c6b24b0b7702949e14a1c6579f51f92e85d3848854eb3e63f2410a5d18c8b608b149e00b14b770b149e30b14b660915d3121c75d010bc483c49ee8e2f,0x2e042784645b]
set_option maxHeartbeats 0 in
theorem s11l5_16:s11L5 s11d5_16:=s11g5 (s11h 20 251 [0x1f0fae2ae4a6ee13198ac69c263197ede23]) (by decide+kernel)
def s11d5_17:=s11s 40 [0xb4cb60201635800500d65a63f0100254d602e403580645b010251e76122e9c9c48ea700403c8018c8f202e0a35802812d920858dc0890437120812a6eb8109c4ae0437041052f040e32f0ce842f057842f04645e241191ea0042d40085e250021e8904947c384821f0904a06e3c4821b805c086e133085e001191e8040087a,0x27402d80805aa6b010081cd600b4cb7]
set_option maxHeartbeats 0 in
theorem s11l5_17:s11L5 s11d5_17:=s11g5 (s11h 73 257 [0xe9894c766262577309e4c7269f67d34ff3a98f567531af53ae35d2753ed7eafb5c7a35fa2e656935987cacafb5d661a8982bd1398f7b5c66731afdaebe47ab]) (by decide+kernel)
def s11d5_18:=s11s 40 [0xe483149e003649ed36489f72c13e75c27a2d8bc022d93c008193c922d93c01f296c012b96ec07195e7f47e24e3f1b71f801092d801b52dcfd8fc07e2b874802b806540d600f3235b2b05b9cc8b6005cd91ac9bc032358015564793cc89e01916358004c8d601904a9ac05c646b0100b6c0f13c0242e808140d600f4035c0b05b,0xb4489e003bc9]
set_option maxHeartbeats 0 in
theorem s11l5_18:s11L5 s11d5_18:=s11g5 (s11h 40 284 [0x74d3d31fe69359d90fefa61e734ff3212274aa7212df70e4e754f124ec88fa4257f39323d737293392b]) (by decide+kernel)
def s11d5_19:=s11s 40 [0x54ce62e11cc12b86730e92573158ae61915d8182b9880573048214ea62e13cc07195c674c15dd247e70c123a98b828cf48c12338439824674c48b19d31209533a6ac574cc8ae99815d3402ba62430ea9ae0a33843a62467b82ae4fa011f8228127940cff93ca04616ee14093e914093cc14095d314095c034c93c9382e92ec5e,0x3048b19cc02246730482]
set_option maxHeartbeats 0 in
theorem s11l5_19:s11L5 s11d5_19:=s11g5 (s11h 44 284 [0x130025eb7dbc12e5bede096adf6f04b0095adf6f04a8094ade094076f04a00938630498efc6092876f0490304916f1e5f6f1972f2091012102401]) (by decide+kernel)
def s11d5_20:=s11s 40 [0x6ce120a73a8b6b22d924852f04185ea07185e2580b1b8112c06e2580254dc4ae603712c0c8f44a0603d12c128f8709603e5cc04fc0c8b703016c3bc513c364513c5a490a358818a27d028fc424516c6d4516d77c7e55628b645228b60ab0a35fe14570e91457600851ad20a2e84145eb83051ac950193e93227b0a44f57b144f,0x5387195c29d916e00539]
set_option maxHeartbeats 0 in
theorem s11l5_20:s11L5 s11d5_20:=s11g5 (s11h 32 292 [0x4cc0980460978797825c2e77a82544e09481320c84826414e0968131025804c55fa09585448eb82501]) (by decide+kernel)
def s11d5_21:=s11s 40 [0xb610327d078fdb242ed068fdb042f1c24d8b214e126c12a8524d832cea4832caf71b1433920a12c6b0a1645b3848284ea48964bd8891635e2b84fc4c8b78a016c3bc613c606c93c95c616e82c7e30424b613e30ba3723fa091f8b98c646b26f18c8d651e30b651ec8b631916358218c8d631904a9aee0c646b2eb185db814e4f,0xe6d62f401cd2f077b627b60d927]
set_option maxHeartbeats 0 in
theorem s11l5_21:s11L5 s11d5_21:=s11g5 (s11h 15 255 [0x139026c04d409c0138027204e009b8137026c4e09a813402681]) (by decide+kernel)
def s11d5_22:=s11s 40 [0x33a9c40482550a705a491b4e120af2c8538482bc2550a482be854ea7091559d4e7e24753880932489c6412a6d3857a48ea7065491d4e30095369c404a0244e3080793849d2cea703bc9e7090cae7090429d42bf815ce15595f8322d87fb22d9c40c8e74263f3810bd03816ce208073a111f921cd2c6e2439a12a6e2415e39a76,0x64b22d864c02dd0c8fe85c7e5d650ae7090779b4e2024590a80914d9d4e1224]
set_option maxHeartbeats 0 in
theorem s11l5_22:s11L5 s11d5_22:=s11g5 (s11h 20 314 [0x1c265312984c5661359eab9266cb49098e524a4e491]) (by decide+kernel)
def s11d5_23:=s11s 40 [0xa2d9209b2c6e044826cdc4826c254dc4ae04d9b8904d8719d8905784d9d826eb17a004d978905684d9b834c904d9b89077ca368b492946dfc4a51d493a697594a09536b09412a6d3e7245d610251e4baeb174bae01743be513c913e93dd347e125178f9c7e487cc9e4a87c9e172c89e172c09e17248a19c2fd916e8747f4363f,0x1230327869940e333b0f85b75709ee838caeeab16d83]
set_option maxHeartbeats 0 in
theorem s11l5_23:s11L5 s11d5_23:=s11g5 (s11h 25 319 [0x7b1ca48dbd65e53c88cd67ea84c426e6475febfafd11d7]) (by decide+kernel)
def s11d5_24:=s11s 40 [0xf9218fff12807304c89e89916d0322d8b9b227dc644f207644f1bd645b2482a5e1bb645b28bc2570ef284f243424f281b24f0b7244f38728572430650ec5090cae82e14339410327a698bd34ca13d34c913ca0719633a8b942bd12942b940e309533dc0af2867405191ce88c7e5121742142f208050e74423f0ad644f6015a4f,0x17121c9e90e1c6572611]
set_option maxHeartbeats 0 in
theorem s11l5_24:s11L5 s11d5_24:=s11g5 (s11h 26 328 [0x12fa7bb3d67a139788f2f8cc7b7b4c4de33139235fa33498d7]) (by decide+kernel)
def s11d5_25:=s11s 40 [0x446b802064ba291fc0441c6733b5805b802125ba271f857c04473229805bfd00a7fa016d8401ef35b00eb806b803ae5b195805b1931db01932dc01932db08090f2c20043d308058d6c0140358c98fd84009535b0b900d64864cb6c2016a9ac5a494035877c027b020727921032786c8bc906c93d8402073592802066b801b24f,0xf1c02dec2500f301104a9ac5a6012ee40]
set_option maxHeartbeats 0 in
theorem s11l5_25:s11L5 s11d5_25:=s11g5 (s11h 57 216 [0x5800af9382bcec6139782ba19bd92894a6fa415902ae05600ab27f823803b40ad815a02b205600a8814e02ae05580aa810b02a804280aa815402a604249c1520210054c0a90151021a0540ee20a7ab8298ec705380a6810c02981]) (by decide+kernel)
def s11d5_26:=s11s 40 [0x6b602e64f60c8254d6c2e323587592486d6090254dac2e2436b048c8f24820f79b83ac90437300812a6e617021b9804647a241121f02c602235886c0446b383805b383445b80e0b70025cb70111635828088d67063fa2b1fec8059d900b61c300b701116a9ae0103a235903a4393e0222dba796a93e110393c5be016c9407079,0x655916d80b9b235937b0646b0eb644f60c8b1ad80264]
set_option maxHeartbeats 0 in
theorem s11l5_26:s11L5 s11d5_26:=s11g5 (s11h 38 218 [0x3a0879deb82dc05b4087015757ef6b82d405580b6010e02d605a9de82d205940b48260b0816802d0059c0b3015f02ca05900b1816202c49782c21]) (by decide+kernel)
def s11d5_27:=s11s 40 [0x87c0890bc08213c3ac213c2242e9569227b00ef27921fb27b00d927b07532db07512da2e8bd822e93d80b493d174913ee0eb93c656e13cfac5ec0fac9f70fac9ec040c9e48fac9ec10449ec0f94b6c095cb63ae1c657a2f1fa8ab0278ce8ca95d808496d80da96e8b47ec04649ec3f15c3a5815d8321ef35b00eb646b643ae5b,0x18042c6e600821b98044]
set_option maxHeartbeats 0 in
theorem s11l5_27:s11L5 s11d5_27:=s11g5 (s11h 48 288 [0x2e62720b93a9f692387ecdbcf4eb82dc05b0ef9e0b70171082da05ac0a63a6382da4f5c1607cc84882e04f5c17002de3a5416f272129ebb198729e2482d41]) (by decide+kernel)
def s11d5_28:=s11s 40 [0x568bd815693c7ec5ec07ec9e087ec9ec02c49ec3a1758382eb05458d66863f089604f68c0b1ae8c47ec120f79b58075a436a41d72e8caa42eb04858dac01243682484f0eb484f04109c11117822a2f34085e4010bc23a10bc107dcbc29e10bc107d4bc1171798041ef370758427300eb086e083ae5e0868a5e3b7085e195085e,0x1d632a4f3b71952b9]
set_option maxHeartbeats 0 in
theorem s11l5_28:s11L5 s11d5_28:=s11g5 (s11h 52 372 [0x4b4ad26425dd66466b8acda6f309aebb4c57d993fe5a69fafd15f6b8d71e8d7e8d7ead155af9fda9d7ee391ed7]) (by decide+kernel)
def s11d5_29:=s11s 40 [0x91e864eb16c64d916eb322c6b055991ac465913ff322b874b22bd66412a6bb95991aff1264730d9644f173acc8d61dec89e4df5991acaf6e13caf438caf712249f46e3fa351fb01252d8cfb02db01472e885b02eb04672eb025b2f0758eb93e8cd813d81159758762f1a28f793c75cd14aee2ac09e76e3de4f6025e5d601ce5e,0x7eacc8e61d35991cd78d916de566479c159]
set_option maxHeartbeats 0 in
theorem s11l5_29:s11L5 s11d5_29:=s11g5 (s11h 66 388 [0x199033006544ba832825d5348326065c0cb01950328064c0c6818b0324632ea41913bb297529c19203224e0c819c999063c625a48320063cee0c7018d3a906300c58707ffafdae0c4018a572520c5018966969f41890d75395455061c0c414551061c3d]) (by decide+kernel)
def s11d5_30:=s11s 40 [0x70b564571737c4f16f645b24e191e478d916f612647944c8254d681904a9ac5a5912c5a5913c5a493235dc44c8d682e3235881b225881b227dc103646b519b8c8d6206c8b6a32c8b64840d91ad045913d1320e339a8bb22d9dab22da8ab227884b22d8dab22d857a264732ab645b229645b119acc8d648b5991aff3229fe645b,0x245a4495e8e5913fa322e8b9ae27898b227e4645]
set_option maxHeartbeats 0 in
theorem s11l5_30:s11L5 s11d5_30:=s11g5 (s11h 40 396 [0x6900d187068c326d49d59fe0cf019a034206894241a14a9a33d0681dbbf419f033c06740ce1ecc09066d2faaaa9c9d506684ea8332065c0cc0196031c1]) (by decide+kernel)
def s11d5_31:=s11s 40 [0xd913cab4113cab5913c2c513235886a2646be88991e5c322db844c8f212ec8b689916358244c8d6162c89ee191751325473089644fd8c8b61c2c8b668680b6686c8b681916358240c8d681132398b9a2646b17340c8d64de8991ac9bd0323595ea264731732bd27937af293caf5794af476c89e9168991cc9bd22c9e2e69124f,0x329645b363645b6428e5d10b645da3f1fd1e8fc7e]
set_option maxHeartbeats 0 in
theorem s11l5_31:s11L5 s11d5_31:=s11g5 (s11h 16 421 [0x262530988cc46696456f51098cd6e51]) (by decide+kernel)
def s11d5_32:=s11s 40 [0x13de602f08ce027fec0570e9c0577980ba1df589f583649e4af58b758424b7f89163382fc48cff8904a99ff5c23fe2570ce2dff8ae1abf891d7f5c27fe0e32b8cefe2b88cfe2467245fc48ce1d248b19c3a42548e1d248254ce48a1d248ce23249e1b7f1278750e924f0ea2324b01b8914960377e2580ec1d24b01d893cc07c,0x1d3f8ae09e13de04ac7c119784ffcf0ae1d2f0ae0b]
set_option maxHeartbeats 0 in
theorem s11l5_32:s11L5 s11d5_32:=s11g5 (s11h 33 427 [0xeeb970bdae68a9a4b9c2673e8cefccff5dd4a67244e489c94e68aa1ca764d1509892933549c8a7]) (by decide+kernel)
def s11d5_33:=s11s 40 [0x2a6b4db244f0afe4572591f914d2093c8a4113c4e47e1de15e4f0af0d9278b785795c9057b83a85799395ee057a23385788193c6742bcb19c2bc424a615e212573851b8579c295c90578849cc6742bc254ce48e14af702bc414ce48aacb1ac8a491635914dc27b4ac58d60bf11c467f11c467f13c3a4b11c9143a48e48a1d24f,0x1b52458d621212a4b109095278da84a92d36c5e33a2d24f2421212a6b1b5241]
set_option maxHeartbeats 0 in
theorem s11l5_33:s11L5 s11d5_33:=s11g5 (s11h 39 167 [0xdeb84837806edc241ba037606e80da01b2036206c0382e006680dc81af036c06d40dc01b7036c06d40da01b4036606c80d981b2027a06c40d813835e05a009900f201bc1]) (by decide+kernel)
def s11d5_34:=s11s 40 [0x8cae49c0719d5107184a99c5a438c9e20a1c658ce9be20a1c6672570e32b84d8828719d8e14414ae20a1c612a673b509527abe8bd3744249621224e5b1b91092d88496258849627a6e88493c6d5d549636e36a5b1b52c4b1dd1f92a4327abe92278ce87793d37490849ac42475cb62de2125b2421258d636a49d54d63c636a5b,0x2089209b3726f9209b37220e32c6710d441c667701c657a4744573b5a45279da962787787193c5bc3]
set_option maxHeartbeats 0 in
theorem s11l5_34:s11L5 s11d5_34:=s11g5 (s11h 30 446 [0x1d9884c766c4a84d394c71e26333990cac4a8ce66c4ad19162149cccc587519a71]) (by decide+kernel)
def s11d5_35:=s11s 40 [0x827dc08527ecb84f103444fa4f10327d2688193d46c40c9e82a2064fb84c24f16fb84f3e9244f2573a1b495c706db84864f1e3b84f2570214dbb095c3687788193c95258819b8920a8819b895c415373ab8bc95e9249e4ae089e3323f0ef10527926a52788286c93dd5c913c41440c9e9b620a4f24d424f257b84fb813620a6e,0x5a43649e2d24b71b517c5a491b4fa45e7d2889f73a13ee3]
set_option maxHeartbeats 0 in
theorem s11l5_35:s11L5 s11d5_35:=s11g5 (s11h 24 452 [0x3b8dbc709968bd3513aa475323ea465f398e3309939553d8eb]) (by decide+kernel)
def s11d5_36:=s11s 40 [0x98c7e3c62925e1491f920852c6d0448214da77248214dabd248214da4979cbabce10a5d5e71fec2458dbb011236ec242927cd849364f848524bc4898cba48adcba4c212a4f16f0952792e812a6d24e0254da4935c9e70e12a4f36509527921830953719384a93d04c2549f4a2489e48612a4f1e3095279208509536ec2412a6d,0x890c9ed090cae8890cae3c74a64f1e357f278f196278f182278f1931974]
set_option maxHeartbeats 0 in
theorem s11l5_36:s11L5 s11d5_36:=s11g5 (s11h 21 417 [0x7349c1cb039877072c0df01ca741c93b97920e3a1cb19070c30e71c8a7]) (by decide+kernel)
def s11d5_37:=s11s 40 [0xd10d25d0da49c16368224e0da49c1079f09385eb3e1220f2f05892706d10d24e0da4873cba48bc4ba1dea89e49c2a3a9c396279c3a22b9b296279b2d2c93cd94bbcbc48bbcbc4860cb1b9d645e49d649e1e6489ed03bc9e64e589f4ae64e4f3bb3272f2099627a09d2a93c91dd979007793d006c93c907a95d01270752432c4f,0x25d0b1b4112e86d24bda5de8bda5d5ed1f85892e86]
set_option maxHeartbeats 0 in
theorem s11l5_37:s11L5 s11d5_37:=s11g5 (s11h 21 461 [0x2d6b256a6478c8e5309ad6139984e6627349a691]) (by decide+kernel)
def s11d5_38:=s11s 40 [0xac112dc850d9dc4f0ab0448cf98906c9b73022446a8ccc1b24fcc4b71b41122353719591a9782ac96e3a855922be62446a7c2446a5e0ef444f441b24f254c24f581444f2612c4f044c24f261a5f27930d2e93c2c49849e21a4c24f16f2c4f042de4f16fa5b278b7ae093c5bc73cba39e3f16f20f2f1078fc2c45bc9e21a2de4f,0x36698c9ea1a1b24f0d91d3278ba86c93ccac111a9b8cac3649e4836771b42]
set_option maxHeartbeats 0 in
theorem s11l5_38:s11L5 s11d5_38:=s11g5 (s11h 19 353 [0xee36483b4076c0ed81da03b407640eb01d803aa073c0dd01d703a6073c0dd12a51]) (by decide+kernel)
def s11d5_39:=s11s 40 [0x1348d186b46b185b1130430d62260851acc08995c01e113358011348d358011348790022610f40044c11ac00898c3c889842f089821c6b0022638f34ee3fa751f925f12f5398fe9c47e48ef4bd4de3fa6d1fa8ea0b97842c920b9f0920b97892f79783be9ac9e1df4d24f6a90ef27877b5393c3bc81c9e483be99cdd4ca1b24f,0xa791f88985096f108996d235213c44c12435b048d27b0113046b1]
set_option maxHeartbeats 0 in
theorem s11l5_39:s11L5 s11d5_39:=s11g5 (s11h 28 432 [0x1d77707840f1bb6f078c42283c40789d0785dae0f0860df81e003bc077c383bc077432fddc7]) (by decide+kernel)
def s11d5_40:=s11s 40 [0x147ebea28b6bee28b6eb63f2f33057a831f979842f0e5f52d979801c79a811f97985295dd09f96e9fc7e27e1365ec427e5ba7d1f803c27e6b00b065b0027e10f400109f9ac109f8a359813f2b827827e6b13f085e0427e40d4084fc81b84fc80c3d0013f207a13f09d207a8c27e40f4e7e40bcbe640bd4f63f113f85b742265b,0x4e89697a309697906421797dca15ea1ca15ea]
set_option maxHeartbeats 0 in
theorem s11l5_40:s11L5 s11d5_40:=s11g5 (s11h 16 484 [0xf6fed7184c66b1984fa2131ee7]) (by decide+kernel)
def s11d5_41:=s11s 40 [0xcbc60104c99cc0c0993abad982bd23013267a458a4f3058a574c58a57ec1325ea891f82081326e5d3085e3c10264dc79e13c704d84c9f310e0993c803c382651201604c9e472c0993c801c102653001e0e3c80043826512b0264bab0264b660704c9d401408e3cb8201327c20bf25e0425a40dc25aba240dcaee40bc1ba25a5e,0x2a3c7f51a3f09b7412f12c84c97826c604c9f2a2c7e90a1325e0580264dd8063]
set_option maxHeartbeats 0 in
theorem s11l5_41:s11L5 s11d5_41:=s11g5 (s11h 20 488 [0x902a84a7359978b6f49bcebf466d3eeb84fb10f8c7]) (by decide+kernel)
def s11d5_42:=s11s 40 [0x33d1168ec011696c0020a3359168fc28c22cb614613e5d100828cd708d84bd0a417489c28cbaeba40ba083100a3451df85197aa4c7f5223f8c2021466b391828cf31820519e8e247718e24b71810519ac205197a36a0a33d1c48fc148206d050881ba10e490371c8440f908374bd08274b71a116c83c264bc2921325e5fb2857,0x152a3f75d1f803c1466b380028cf20020519e80280a]
set_option maxHeartbeats 0 in
theorem s11l5_42:s11L5 s11d5_42:=s11g5 (s11h 37 169 [0x7cc0f881f303e007bc0f901ef0c1f103e007bc0f501ee0c1ee03d4ab31ff707b40f601ed03d6183d807ac0f501e903d4183d2ab3dedad1]) (by decide+kernel)
def s11d5_43:=s11s 40 [0x1e840431037460c40b22a3020c41143a240bd1903c9f18d1cb629718b61ba10bc10b1cbca43189f5363f8c37e5e1713c12bc627b2dc651f2d8b8842f041e52f54c8fc274217a304e863d461015c6b8c1171ea31a2cc67c5b1015c4f8c0971ae3065c7a8da971e84c6313f2462b85ac62bc6345d8cf8bc0828d11aea5c7eebe3f,0x3a21881ea3480c413119e0620988c103]
set_option maxHeartbeats 0 in
theorem s11l5_43:s11L5 s11d5_43:=s11g5 (s11h 49 95 [0xfe020003fe07f80fe81fc03ecae0fdab83f405e55c1fa02f2ed7e8ebb41f903f007e5d07dc307e0d07dc1f07d80faba0bb81f403ec0f8eb83ea05d8305d4307d021ff7]) (by decide+kernel)
def s11d5_44:=s11s 40 [0x8bd1840431ae30e896e3020c6b113231ac44610135888c90f22231a3c888c10f532313c446046b8c90ba223063d46101d46e8c0b51ba36a147a8c3b51ebb102f0a090279c3c120750840b1b8104206e084251f0e04207c781081f02103053708084206e8c188182a2840431035461010c411518310949839183104c461d1207a,0x11840431ba3062c6e8c0831ba306147a8c3831e87447d18744bc3a21]
set_option maxHeartbeats 0 in
theorem s11l5_44:s11L5 s11d5_44:=s11g5 (s11h 42 509 [0x113080cee103a3e1030204040a770810ee101866534f840469840268c2020402ebcc75ea6882d777ae7321d4a4f53055991908002f31]) (by decide+kernel)
def s11d5_45:=s11s 40 [0x9f5463faa11fc6e05b8c1fe5ba9f1fc6101146b8c0851ae30c14798d489f18c15d3462b9e8c4f8c20238d67230e3c88b8ee308b96e3021c6b011871e445c7fe2313ea747f1821829b8404213a308084370448f2f045252f291842f1e0842f460858dd18104370c3842f460828f5187043d0808427875c627b010127c60c60a6e,0x46f85b8ce8b617318]
set_option maxHeartbeats 0 in
theorem s11l5_45:s11L5 s11d5_45:=s11g5 (s11h 63 513 [0xba52f5475c20a1a0a108075ede6b28cdc5ae1088209359951842266542083420f206a30840cca87c610799950814107020d57af9e105020944d27d89d72217a42af6b8418229420b0414e84120820931ae3d777]) (by decide+kernel)
def s11d5_46:=s11s 40 [0xba09f10371c7c40f813af8b755a3faab1fc61252d8cfc62dc61472e885c62ec625b2f080a4793eaa6313e3762f29298293d23d494af54f189ea4660a4f8c1ce5e1013c127a919e095e31649785045f185049e7162f8c7164f047164f8c1624f8dd0bb19c176304b97a32a2c6baa51f844c627b48c58d718704bcec23f8c15a4f,0x8d10369a0c40f868374]
set_option maxHeartbeats 0 in
theorem s11l5_46:s11L5 s11d5_46:=s11g5 (s11h 35 378 [0x42c07d010b11e507ffafdae10a0215570855d08495c2130428084dd0848103ba1063a1031dc20b3bd7158eb8d7]) (by decide+kernel)
def s11d5_47:=s11s 40 [0x2d4b11c2d4615c2d4015c2d412e3385a865c760b5d4b8ec41a16a4720d0b52785ae42b8234b8da6832e3e1ad4b8f990d15721a2e827cb8dc262f89f91f15c2d5f15cd3e2e9f1902e820c41722903d713ce24274b60827571ac27432e3d09886206ec808819f2062076c9a881db204e95ce642075171c8570b50c40ec16a13a57,0x640c57c809719f2065c76c9a971d84c7211c4c7213c]
set_option maxHeartbeats 0 in
theorem s11l5_47:s11L5 s11d5_47:=s11g5 (s11h 45 373 [0x89411182240436088c10d06610c822267e329844008841100a610f9a10e821b03e8087810e821a230a10c83e10e0610d9a10d021947c2180842e07ec10b01e957085c10b963]) (by decide+kernel)
def s11d5_48:=s11s 40 [0xae2f0240b8d615ab89f55e3f3e31f88b8c2d8218b8d600f2e358008b8f40142e3d1e5c4f000971ac00c5c79f0b89e116b8b6122b8b6182a571e832e2c6e041971a81065c7a041971b832e547a681971e830c5c7a001971e81065c6b05a971bb5225c7a41a971e874571784c432e37098ea5c6e20d0cb8dd90111f20c2b80c857,0x2c5713dc2e2e84bae2f044ae278e0]
set_option maxHeartbeats 0 in
theorem s11l5_48:s11L5 s11d5_48:=s11g5 (s11h 59 374 [0x232046208c0115022f21ea107822e21ca1173bdfc3e11482267426dfd0f508b51fec7c20604460880116022b17f08749f1081d5c22a045008141148225763fd081011402273b8444087c10e23f5c22747fa112883508983ef]) (by decide+kernel)
def s11d5_49:=s11s 40 [0xd09d2d8209d146b3013a574c13a5709d09f2ed598fc44c09d3584ebb196c40209d3591384e974e293903a96b902f04e86212930702743104c04ec80c4130f02743104c04e840c7a09d0c40b228104e86208a3bf09d2f06e84eca3a8a584e96c304274ba13a4f65b1715272b885ae2ed588fcb257178504113c505713c1225c6b,0x40c1cbc55e40bc703e481d1a04e9635ba09d2dd5c8fc277816eadc7f56a3f22]
set_option maxHeartbeats 0 in
theorem s11l5_49:s11L5 s11d5_49:=s11g5 (s11h 25 560 [0x238742370c238046e6c291846a08d811b0235046808cc119ba9359e4fe64a4c484641]) (by decide+kernel)
def s11d5_50:=s11s 40 [0x6e2e214257184f65bac91f8b885395eb1c7e2e260af58a3f1719c57004f65b00a3e5bac31f996902f2708deb047f57e3f1e5485d3869257106925b31fabd2798f822798f862d8831f2da70902a820c4079514703101e54a1df8f297aaec8179d946e70d2481d4d243103d0b89a495c4e48178c7c3103d020f9206e0f9367206e,0x2b349ec9e2e280b19d013d95d056595dd9c]
set_option maxHeartbeats 0 in
theorem s11l5_50:s11L5 s11d5_50:=s11g5 (s11h 17 569 [0xc6d68c26d1098cc63098cc47d]) (by decide+kernel)
def s11d5_51:=s11s 40 [0xc8fc41a396c52c416eb5c813d614813d38437481d6b54813c604817bc06e9033820dd0c41141ba1882a4906e862129281903c81b83103473d0a586207a3bf0dd2f5698bdd9ca15eb447ebfe3f491285741bacf27a0d9627bb286e95d4843103729086e91d2443103d24886e95cbd4817906c3103d06086207c5fd205e27b2c4f,0x29630b60052cb7e03748e1221ba5714b0c5badb1f86ea42ed6]
set_option maxHeartbeats 0 in
theorem s11l5_51:s11L5 s11d5_51:=s11g5 (s11h 15 377 [0x1308f011d8611d823a5707e839f8eb8fbd]) (by decide+kernel)
def s11d5_52:=s11s 40 [0x9e2016035f4d440f8e35103e0fe902f6a2010a7cd9a881f35185978d7751794a4817b510182930635103b06b902f0f5902f02133206e133603206e1332030f82663881f011df90371dfd7090373b686207a76b205e6010c40f441da4bcb0a2f0b90dd2385f86e95c37464a3ad6f8feb747e00d1cb6296b1e4f14b044f14b5457,0x13082436880441222661a206d1008d1044cc0c40dc20106208a9980]
set_option maxHeartbeats 0 in
theorem s11l5_52:s11L5 s11d5_52:=s11g5 (s11h 15 506 [0x80810b1175ae10b23e862845008f811e823d77a31]) (by decide+kernel)
def s11d5_53:=s11s 40 [0x7c1190c40ddf83103b07486207608182a4f41031637020818d4082063d020818dc1032a3d340818f41030c3d000818f418e10bc1079cbc2b210bc10534bd2021781040c4115202103e780c40dc1221881e83548176b947e61a40ba0a406208904f081b5e0c797413c0c41120820635915902e902902ed718fc110486d5d3485d,0x4f0310453c0c40626003c0c4130f24103e020c42b22a410ac]
set_option maxHeartbeats 0 in
theorem s11l5_53:s11L5 s11d5_53:=s11g5 (s11h 61 238 [0x24e3b9e84a0093cfa424e7424d04961d3fa7c24d0498ae12588c9294fa7c24a0492cf09100f5017747fb1fe8490090dd091c1232bf424502f0afd0910121ab84840905d4fe120017703d4090011f823376bf53fa091]) (by decide+kernel)
def s11d5_54:=s11s 40 [0x549869203104c4827f0c411861320310464808d0c41281fa1881d03f64062094901861882601480c411520310189801203104c13f86206e08d0c40ec1fa1881d9e102c6e04f081b9e10187c783881f1e0c797863c8179e062015298781881646027818822013c0c413009e06208c781882a4c3478188261e0c7863e0c786207c,0x830a690451c0c29a412861e1881f0c343103e0630b2f0a4862f480c402a531203102c8c05203104402901882601480c411920310]
set_option maxHeartbeats 0 in
theorem s11l5_54:s11L5 s11d5_54:=s11g5 (s11h 78 206 [0x26b27e134826804d809ac9f84d2e84d0efa90979ea425f04ba096c133826604ca099012713f849a0901d098c131026104b6098012e3a12f825e046807fc126023f04ba097012b025b7425804b4093412723e122025704860965d0958566b84b0090812b8256049809041ea253fa7f095412a024e7a90948128ba129825204a21,0]) (by decide+kernel)
def s11d5_55:=s11s 40 [0x1d80062141147831035003c188228006212930700062098001ae40f41ae1881e800f6863d0f686207a3c1881b800620591400106208a001880c4c021c188229dc43103e30286207c0c3a65e2350c5e0418e18822831c31054920c70c4252510743103706205227c0d50c40f85661881b91c43103e24986207c0cede5e0c5de5e,0x192902f0620325260e062031303961881e872c30c3d062030b22810620311408310148aa41881b8c0620764c188]
set_option maxHeartbeats 0 in
theorem s11l5_55:s11L5 s11d5_55:=s11g5 (s11h 49 376 [0x2c57a5e2c7909d0138a3f5c2744d9a721e12c82500452091c139ba11e97f849e09181e13997f8452ae1e1388b3508f51ff53de84e009bc137026d04d8ae137824504dc09b435fbd]) (by decide+kernel)
def s11d5_56:=s11s 40 [0xfe86207a4950c40f41121881b9a0620591409006208a0c40214f9b03103e1ae862f062037a7a1bb0c40f4ee640bc08310288a0c40a2a4905686206ef81881e9d06207a0c425164620f86207c0b90c40dc17e1881e83243103d20f902f1c0c40b230e200c41285761881f089c3103e026c188228e360c41281880509eb106207a,0x20c4112282c431037740c40f8e03103e06686207a0c76640f41882a2c8a0c7665e0890c40d4188723d0]
set_option maxHeartbeats 0 in
theorem s11l5_56:s11L5 s11d5_56:=s11g5 (s11h 32 629 [0x14c2633ae27ea89faa7f29794d33e58c989a333e6b9fea21319fcc575d2e54c56bc0909bd91]) (by decide+kernel)
def s11d5_57:=s11s 40 [0xd085e20b0ba403c49f5d23fae71ff82050ce1880929e867c3103d062028e7c10b0c40f835e1881e83303903d020c43722010621b915981062088cc0831045188820c41140830e99a8106203a68a2090418d44120831045660c40f1983103d10486207a041886e4666041882301061d337104820c6e0c4371f3306207c2090c5e,0x180440cf5d660ae70c103aa62030eb68813ce4e2075084281b8f04206e3c3da4f1e]
set_option maxHeartbeats 0 in
theorem s11l5_57:s11L5 s11d5_57:=s11g5 (s11h 57 81 [0x13a0271045c07cc139bb9c21004780835fff5eff84fa0a28143026705120a1813f8288050c0a1c12a3a7fc2860508099c12a2ffc7c2490506cf0a10141828204f88f89ff09f0140027c04fe09f8124827d04f8f7cffb1fae3d]) (by decide+kernel)
def s11d5_58:=s11s 40 [0x8a1093cba4b13c117493c2c4ba49e21a5d24f704151d4ba5515ceccb13cecebb49e1e6409e38240b1b9254b13c807a95d024a95d0382075405d2570440214dbb081636ec0440dbb175cbabae40ba4098cba08c2c9e6ba589e6ba089e406849e16e409e40c0c9e710102c854040a6cea8089c81d4e100a13a9c0a720751cbac5e,0x4073cba16212e40dc21a12e40ddd025c81f1c04b903e024212785]
set_option maxHeartbeats 0 in
theorem s11l5_58:s11L5 s11d5_58:=s11g5 (s11h 14 152 [0x51609e413c3a13b8269777fb4613a8238046c1]) (by decide+kernel)
def s11d5_59:=s11s 40 [0x90a085d486e46055822067cc4371b730e993ca94111ca9410e999c10ba8e99bb3101d336952822067042ea40dc413b89e4124371b482474c9e0ba1036858f4206d7040b1b4138206d7041824f82dee081f1c2ea97575481742c5c1036886b8206de865e40f8e0cbc81f025c8163702097206e2039e5e0972039e7c0972f1207c,0x4cf01784cc60a3c981332bd7a8fddd4817abcc7ec1640bd5e23faef1f8558221b]
set_option maxHeartbeats 0 in
theorem s11l5_59:s11L5 s11d5_59:=s11g5 (s11h 41 169 [0x376ff7d70a28149028f05240a20147028605240a3c142029105220a08146828c1ff0a40147829005000a34147828c04fe0a38146027d04f80a34146027b04f408c80ea00da04601]) (by decide+kernel)
def s11d5_60:=s11s 40 [0x11f8488a2db068fca0cc15ebfc7e50738ae50610bc5060071e6bf47e50614a577418b62ce3fc418b664a3f041851acc062b803c18d60035cb60010635829018d611a18ae09e0635880418d4004063d3823d2eec23d2ed7d8fc211e9784cebe49eeee3f133e85d133705daf71f89984297760999744cc40c9ff84ccae2661365e,0x912857b032857b0]
set_option maxHeartbeats 0 in
theorem s11l5_60:s11L5 s11d5_60:=s11g5 (s11h 29 86 [0x16fed71f638528ec7c294048e09189f298526ec7c29327d3f8f1f14fd87b7d9c9]) (by decide+kernel)
def s11d5_61:=s11s 40 [0x6a371ad428f820c6a3b080d72f00100b522801ad47c103d65e042864e143445e143285e6c2865e143145e002865eb0b1432f0a1d84979df450cbc28760e5eb051432f0a1bbd97a60a193844c143370a187297824c50cbc2010a19b840a1a23d08402867a143485e1435c5e602865e342865e3c3085e847865e283d85740ef257,0x85dd2f0235a8dc6b5223d2035a8f46b5143e3635a8f930d]
set_option maxHeartbeats 0 in
theorem s11l5_61:s11L5 s11d5_61:=s11g5 (s11h 28 661 [0x1265fc426213198a4c42633119af3f1c47f71c7107ff1c47f7]) (by decide+kernel)
def s11d5_62:=s11s 40 [0xb401ae5b0d7185ba41ae4f301ae574c1ae570d75c5eeda8bcc1e3f05a821bb5045c7a3da821bb504147a043d64f3c3d64f1eb085e1c3fa5b01a961e400ed411300070f59e752c2d8ed410f561a3f85a911ea13b197843bf9784049ea4492103fa5a103fa88f4207f4bc2106a28921dfd45e115d45e99a971bb208d476103a25e,0x31a971d936a5c761d1145e041ae4f0d7445]
set_option maxHeartbeats 0 in
theorem s11l5_62:s11L5 s11d5_62:=s11g5 (s11h 45 540 [0xa70152bde15202a63b854a0a9011e9bef0a6c9f0fa09091c1233b0a655fbae15102a30546ec3ed52142a2054277854208a014f1deef0a74150029f1cc2953b853e1]) (by decide+kernel)
def s11d5_63:=s11s 40 [0x90f200d063c880c1167a1012e5e99209e2014835c8485d112061e4404695e63c278804f0d6f12175e1a2e887830f3a883cbcf063fb191fea1492f58b8fcadf5178386c54bc1c3a8a1d9e047fa8664bc1376265e40c2657b111fa94942bd878ff03a29787f4516cc02d4671a931a8ecc1a60ae353a8bd48c6a33b088fe96a5c6e,0x23418d60260635800c]
set_option maxHeartbeats 0 in
theorem s11l5_63:s11L5 s11d5_63:=s11g5 (s11h 23 678 [0x128a7309f467d72d4a62b6d709b72a2d91d43ffa494dbc71]) (by decide+kernel)
def s11d5_64:=s11s 40 [0xc1026e986831b84023419146830c3d0810f0c7a100830a451a0c28f820c063b261018ec00406a08a3c2031a801e101914004060814500113032280080c91300041a0c98006831e80080d73d080d70c7a002031645001008322801a0c7c100831c32284029019146a4063e0808d0c760fd1018ec2013c0c8a786831f0106486b,0x3010083228d060a93d1a0c58dc08d0635023418f408d06371a0ca8f4d0d063d1a0c50f8d8d063e1a]
set_option maxHeartbeats 0 in
theorem s11l5_64:s11L5 s11d5_64:=s11g5 (s11h 60 683 [0x11f177d4bf8e5fd26f358f1f27d7a64647699ce5f559c95ac72fe5fc995098ce3eb33b22333b2b1c72294664528e2d12b17dc718f95911994e3eb19ae3e131]) (by decide+kernel)
def s11d5_65:=s11s 40 [0x101260832284020db915984020c8acc2031e84020c8914209cc31e84066863d044880c6a68203040a29a080930c92101b91e840fe863d341018b2284020c51142031454921df0c5e1150c5e10e831e84064863d0841f2f062852f1e2862f0804d8322b1080c7a100832445065c1026e981971b84020cb915904063b05a880c76,0x83c72df80020d62049cb62d620b71001a3c880c25e7c103aa18f83e2189c207c431b84020c1ca8a]
set_option maxHeartbeats 0 in
theorem s11l5_65:s11L5 s11d5_65:=s11g5 (s11h 49 538 [0x2cd05980b2c1650616602cb05940b2415f02c847c70b1d1f1c2bd0e1629bd51c22a057877858c0a8415d9de16282ba05860b0816202b905860b0815c02b717fec7e3f5c21d05800b0496285801]) (by decide+kernel)
def s11d5_66:=s11s 40 [0xfd057d05121d4d682875006b41e53ac5e213ac9e203c49f10814ae2024c22ce6206e4b62025c22cf4126116571b7105b09309f2bd908fec7c7e209d4b62a220b7e041433880912873883be57f0909e13e90ba18290bb10a243ad8e8ffc1a279a08b2d8489a2d9a09f2ec43450eb6363ff02061ac404f8c3c880c11879104965b,0x402146b1060ae2010e14892f7145d1d]
set_option maxHeartbeats 0 in
theorem s11l5_66:s11L5 s11d5_66:=s11g5 (s11h 29 718 [0x4fafaab76f169d5a2134eb3298c6213299cc2623349acca62935a7]) (by decide+kernel)
def s11d5_67:=s11s 40 [0x10e35821c1ca6b0930438d62010edc89cc2010e44e61038f24e638b61122071ac410b96c10e486b00207164488585d3c2071ac04c1c6b003921e442c2dcc0a52785286d95c4020a535880a55473b251f88f85b1008854d76463f101425b045ee4f005ee5d985ee4f1008bdcd608717b9ac44c186b10f185b100861ac0081879,0x5948fc704596c7097976c9c7e40a38ba3e2389e2]
set_option maxHeartbeats 0 in
theorem s11l5_67:s11L5 s11d5_67:=s11g5 (s11h 16 725 [0x2633177c67314e1318b55f57c3e1f]) (by decide+kernel)
def s11d5_68:=s11s 40 [0x113021b82072978206d978584217824c21784040a93d080858dc2010435080410f420104370808a8f4d04043d080890f868217041a087c3410bc2020c3d001010f420250371e1010dc0260437001010b228008041114002243e003410f800404189898109e20104359a085d013141b800804a114014243e0034a0f8004281898,0x8a46b0020c1cd30010730021f1e8404081374c084e]
set_option maxHeartbeats 0 in
theorem s11l5_68:s11L5 s11d5_68:=s11g5 (s11h 106 95 [0x9d0bb817980ee742f002ee0bb417302e502ee4ff42ec742eb2290ba817911cf42e905e20bc0330bbc17702ed05d80bac17502e905c801901f07dc17402e705cc0b941723bff42e405c6ef7f0b7c1713a0773b5c0ee05bc0b855fa16e82e002ee10b71d0b7c16f02dd05b8afe16d82da27c2da07ddeb85b203b8ef85b20b6021f,0x342f734617b1a1742b81dccfe81dc0b9d5fa17a817476b85e8e85de03b]) (by decide+kernel)
def s11d5_69:=s11s 40 [0x6800468d20011a3c800468da00d223c8034a8f2d001a3c804068f20045cba6845cba0041a3c80341026d0130d1b40083459120040234893c689e0011a35801032822401e1031120040c081448011306224008796400810f3c8010f187900206164480100862240087974f08186b006861e4008796cf08146b013051ac0241479,0x1e484f006a81b401e346d3560bb38d17401a0a93c803458d200d163]
set_option maxHeartbeats 0 in
theorem s11l5_69:s11L5 s11d5_69:=s11g5 (s11h 86 758 [0x532dfc636feaa4e66ba89cda625bfb5a6aa5df1198916feb19cd265a53ca998815549791989d322331231687cc4ad3c8c698568c4ac8b7f18dbf9595c2eaef949a456449d6a565df09bbe3377c69153d21f77c5df09bbe24e5a3d1]) (by decide+kernel)
def s11d5_70:=s11s 40 [0x4f40036cb1ac58401635da104b016841ac0081f135da104f003e24f002011ac402b06b9c2011ac0080c535880418a6b1018a4f00202c4d6004743c8010e0f200404b9e822400835e2105b002391e40081c13d0818d2d804940da00f2436a4b05d9c90ba0121636800490da004243c80481026d013121b4008485912004024889,0xb2b1f8012f2e801d52ebc28fc0082653c801035e790020b2]
set_option maxHeartbeats 0 in
theorem s11l5_70:s11L5 s11d5_70:=s11g5 (s11h 48 97 [0x43230bd0d0f8c30905f80ac5de860e0b8017d830d060c0b4c1589dc2d605e66fe0770305061e0c381820630c3030c0cd0f86040bc830f83000c341861a185830a0c30905e01]) (by decide+kernel)
def s11d5_71:=s11s 40 [0x226044508bc10f4004044898006821e000834113000d043d1e1010d600d043c87580106b607841ad8003479007842845085160f5384283d001131422800850913000d283c001069426001a507a0022cb4f4013b49e00f083588745b11d8bc4d6209f32c13e74c279f78bc01f793c008986b107de4f005b25d004565db01b657,0x3c2021a8f08087a0078404450809e8f41062021e8008081028a0]
set_option maxHeartbeats 0 in
theorem s11l5_71:s11L5 s11d5_71:=s11g5 (s11h 91 784 [0x74e69340d627f325281a9d4b3340d6ce5a9dcc7b732d3df9884c67f3eac6764aafbf8ad6b587c575dab45d4a2ca1335d443e131c66ea462befe336f253129acc3eef8ad7dfc3eefacbb09aa557c8cca6936496a6f32b37e56be5dc94b4c66e59c51]) (by decide+kernel)
def s11d5_72:=s11s 40 [0x404e34790068d7cf2f0e00d1e4008b964d08b96401a1173c808468f20041aa089007841a448034662790068204d20041a08144809868d20261a3c801130d22401a0e53c80341b6791610068f20024cd1e40081173c883422e790078d1ac01a28793800d1e4008b96cf08346b0130d1ac01a48791022e5b1010784f400404a08a,0x68344f219e00d1e401a1e13c803540d200f1a34803c68f200d583c8035e8f210600d1e]
set_option maxHeartbeats 0 in
theorem s11l5_72:s11L5 s11d5_72:=s11g5 (s11h 111 739 [0x194034906300d2030d1c1f0d18193061a2834406860f864a0d0818b83410c340067e0c9018b1ad9ed4619f0323062a1867a0cf030c70ef8ff0c8817f0337064277c33b0c33a05fc18ff0cd819a832006281bff18c338189687c337066c9f543e30cd4199831f066818c3331b6a1899a18e18c86641866469bca195827de86541,0xd0d30195a7a50d2c1f0d281a0032a3bf3d28c34906841867e0cf81948327063c0c7018c86]) (by decide+kernel)
def s11d5_73:=s11s 40 [0x20b64f20041159e4006d8409acc4c008358b08008135801025e790020754f221e14b60265e3580102c66b00202b4d60077cb600454b61720041ac764416c0081bf3d002852d803c52d882192d801092822401e1091120042408144801131222405e48793c2121acf085c6b013171ac0245c790026220d6032083985a801073,0x4188a06b002039cf47a708358010c2a79002119cf24d62096009ac41ac0083ef35802db106b]
set_option maxHeartbeats 0 in
theorem s11l5_73:s11L5 s11d5_73:=s11g5 (s11h 50 845 [0xe373c9b5a132924daf7a4e4f48dffb5a5a46d1bbd093f23fd049a96b479fb46866e5518cf9432d491427daf33e594b45a3]) (by decide+kernel)
def s11d5_74:=s11s 40 [0x610f8204dc2263e37087c1527a10f8b1b84027c6a1009f1e84027c6e10f951e9a087c7a10f921f041a7c7c10f861ea63e278804f8d6f921744027c29142293e37043887c6e1061f1d93087c76106d25b29d105b009325b497005b002051cf22160041e400825b3d00109da6b3c22c1ac65c008358011d8f423d503589b80106b,0x982ae4f100855cd69055cba20d2cbc2010c28a452c58a2f083030a7]
set_option maxHeartbeats 0 in
theorem s11l5_74:s11L5 s11d5_74:=s11g5 (s11h 53 817 [0x16f0d8176435f06bc8155ae50d781ae835c4a4a1ae870d6c1ae1a1adb3f949435a4a4aee1ab83563b86b20d601ab835606a60d481aa8729286a894943533435267ed0d441a5033c06920d3c1a8034806a0b1d4346068a1]) (by decide+kernel)
def s11d5_75:=s11s 40 [0x8b2f2b88a982b8830152731060b19c4180463106011cc418046710e8c1ccc242a883090ea61215cc1a2a883068ea20c0c39cc304f301b6571613057106011ac41854736820c1ccc242e98345d9860519c4180429066120a3a88a460ce10e20c19d30808133a61058ce99215d30818734d30519d3080429069920a3a843a61067,0x1624513c21d20a3688301026798608e22618339]
set_option maxHeartbeats 0 in
theorem s11l5_75:s11L5 s11d5_75:=s11g5 (s11h 76 865 [0xf9f504909498ede502940ab389b76fa9b4a05298c49f5b7d67132f94df5b7ca6d32f947de2b5b462d2e14d051ae3e52d95addbc5a3efb78b08a35327213298ede4928b44905168ede24728fce3551]) (by decide+kernel)
def s11d5_76:=s11s 40 [0x1e6b10f1858d60843c61ac435c93ce3c5e71e289e71e209e45628bb6663f08b145b12f145db311f8f88a2782141ca6b0930428d76840235da1028d64e628b61122051ad20a2c6d049051b4a3d2174a3c517520a08136cc4828da201241489049051ac11a146d986851b440234291221e28bb3060a35d2484f114861ae924146d,0x7891f8210f27887a22da010f2dcc10f2788042]
set_option maxHeartbeats 0 in
theorem s11l5_76:s11L5 s11d5_76:=s11g5 (s11h 55 870 [0xe121bd837a6f977f8486ee18a4c37606ea0de593a86d40dd1dd986f2149f49352321bc03696cc3725a90dc5665661b8037706de0dd81b72ecfce6752c1436d37fc121b603756892c1436b506baa48487c9151]) (by decide+kernel)
def s11d5_77:=s11s 40 [0x1026b9821e30d621f58b62046461ac47e18730e91030e621f80b6f163f12f185d1d5185d3911f8c2ed2e9028c2e8c0db2c6b1611858d6207c461ac7c4613c40219b913984021889cc2061e440588c3588097187a1019a30f21122061ac40e08c3d081810a79d82061e411a186b9814e4f0a70db2b880414e6bb351f88042da6b,0x89821e6b10f0e52d84988796c43d216d808796c29c43cb621e2da5b10f18]
set_option maxHeartbeats 0 in
theorem s11l5_77:s11L5 s11d5_77:=s11g5 (s11h 17 97 [0x37b06fc686f477c2f906fa0f86fa186f8186f80dec1bd047]) (by decide+kernel)
def s11d5_78:=s11s 40 [0x96c606d8409acc4c40c358b08c081358812f1879103aa30f220e44b62061769e481440c3c880ad186b1df185b115185b0b91030d6206fc61e8614296cf14616e60c5c6b1311030d79040c3985a8818730eb1030d668a0c3ccc3430d6c0d0c3c8840918733af1030e767230b766e30b66462061ac430b8c3d08481186b789185b,0x261a5c6d1008d2e44e41068ea31264b692e30b6214b4b6a5620b65b62061ac43c5]
set_option maxHeartbeats 0 in
theorem s11l5_78:s11L5 s11d5_78:=s11g5 (s11h 26 895 [0x531609567529d42a2b646ba655675184c625311cd968c81526d73351]) (by decide+kernel)
def s11d5_79:=s11s 40 [0x1d72e8ca9a2eb034152796068b1b580234696008d1e5802346d606951e5a303479606991e46447ac0644ba68644bac0d043e30341026d6130d1b580804691220644ba1d6689ec011a358c88fe61af93cd7c36cae2011af9ac41afaa398ef8fe630c93c402619359658fe62427880490d608d2435ccbc68d62058cd1ad85e3479,0x1009b1a448bb9a2ee21068f2c0d0f79b580759a369a]
set_option maxHeartbeats 0 in
theorem s11l5_79:s11L5 s11d5_79:=s11g5 (s11h 83 100 [0x481c7039d073e0c201ce00e505de038c1ca82ee073c038c1ce839c07360e681c8839005da0e3416d02ec07320e5017582ea07300e5c07283e1748396072a0e501c9839207220e401c3038f071c0e341c582e8070a038c3038c1c502e7071877c38905cc0e2c1c50389063a0e201728388063657d5f038c17f03875cc387070c1,0x7460adc1d183a20742187400e4c1c780e301c60e]) (by decide+kernel)
def s11d5_80:=s11s 40 [0x9b508e61a36a119a2e96d9a27d9e8fcd04b978f24d174c4cd13cd097976cec7e68704bc40a68ba3e2689e2011a3582341ca6b0930468d62011adc89cc2011a44e61068f24e668b620334d1e4426596c22441a358835c8f221e34b668a0409b661a286d345036cea12668a1d440234511220d145491115345d10e8d1e6636346d,0x62345d0f9345d6b1344f1c9344f345925e98689f30d24d]
set_option maxHeartbeats 0 in
theorem s11l5_80:s11L5 s11d5_80:=s11g5 (s11h 49 928 [0x61d886fce3928943b0075e7fe1d73449aaa1d683e52ad7aa5fce61d703a7075a38943ac57aa1d5abd577ce351874a0ea9a1accce4539543a907500e9cd0e9c7329cc3a61cea1d29a1d20e851]) (by decide+kernel)
def s11d5_81:=s11s 40 [0x15c4041ef3707588086e6010204dcc2604373010082228404647a287345d6b31f8235b8db9811a36e6345d046911ac2c4d13ecfc7e19a68ba112689e6b9175e347e0901a35ec345d3450344ea19e68a1d4d142c6d0468a1b4d1454754068a1d42b4d14368699a286d7468ba7c668ba7c650ba6826cba15a689e09b1a36e23459,0x75ae27b004b8d6c04c49ec3215c2d58]
set_option maxHeartbeats 0 in
theorem s11l5_81:s11L5 s11d5_81:=s11g5 (s11h 69 946 [0x27d9296de51d71b6164a51c96ac66bf6d25ed7b49594ac6723a899aac257ddf27ea8b7f6fe33f5465aae4cb756970a7f29fea73098b44667f2966a27f28a32ad109b4fd5689092014e67ea8c5ab]) (by decide+kernel)
def s11d5_82:=s11s 40 [0xb93c656613cfcc5ec0fcc9f30fcc9e20fcc9ec0b6c9ec0b64ba3ae1b657b431f989b0278b08ca95d80ea976d047e55a209ec07c49e2010eb9ac65440235881fb25b0103f66b10087ecd6207ec9ec150409acd0c416c22580835b4195107368c0204d61d62191ad83208135b098c8d6c040b99ad82408136b09890dac04024889,0xb510f8ec2233e3d306152e96f8bd816f93cb7c413e60e]
set_option maxHeartbeats 0 in
theorem s11l5_82:s11L5 s11d5_82:=s11g5 (s11h 60 227 [0x1e583ca570f101e003c4070a0f2418883c3077e0f0c3ae1d102f506200f203ae1e401850c2f402fe0e7830bcc1ce83c7061c0e701e1038c057e770f081cd83be073405f81cc82bf14aa1e303c607300f141cb82f214ca1de9dc39607780f101e183c205e01]) (by decide+kernel)
def s11d5_83:=s11s 40 [0x79042a39b4c820e791217724c5c67c82012e41e448b8ea26390419c8372083385a84091c2d4404099c2d44163385aa42b85acc5c670b51009720c2d522e3a90685a8833cc49d27880493a6b4893a5d991971ac4080ae35c648b8f22622231af2088c730b51118e731f2e370804f97229f245c7c13110f8dc41a21f1bb2087c76,0x641008ce2979041cf2242ae41090eb91215f24c27e40db2b8b0e42be41008d]
set_option maxHeartbeats 0 in
theorem s11l5_83:s11L5 s11d5_83:=s11g5 (s11h 67 972 [0x5be5371d52251f78ad6d5b47de3565b551ab3731994c6e25b8d45b70adc4a2d1dc0a2d9adc0a2f3ba946dd51b75478cdceab65cd5765467d598b45a36c7c66531ed376addaa2d]) (by decide+kernel)
def s11d5_84:=s11s 40 [0xb89e25eb8ba3e2b89e20e2c9e0839571ac24c12e35881412588141046b10282b8d6205049e4e6b8b621d84b61122171ad22e2c6d049171b46452174645717522e08136cc48b8da201245c89049171ac4c5213c4c522e36906a45c6dc866257c820204cf92611f24c2be41130ce22b90af9040549cf2082c67c820118f2080473,0x100927cd68ceb8ba5bf309e5beb89e5b6b89e456b8ba626]
set_option maxHeartbeats 0 in
theorem s11l5_84:s11L5 s11d5_84:=s11g5 (s11h 86 549 [0xb07c6e86b40fa833f21f6023007d00e10160ba116022b07b00f4c1c203cd07d2799e90b0411503eb07b40d641f0839507d40f801f4839407ce0f981eb83d2079e0f7c1c583c307bc0f101c503dd07d00d5c1c4838807ac0f9c1ea83e6262ad0f941ef8698aa64a99287bc0e0c1f203db353250f8430f8c992dbe1ee838205801,0x70f941ec83d4070a0fb01cf83ed07b879543d]) (by decide+kernel)
def s11d5_85:=s11s 40 [0xa626909e25e90ba3aa90ba90bb4ba40a90ba3e2909e20124dc89cc2012444e61090f29150409ac4066a43c8878f2d84488486b6890204d6239243c94481026d985121b4a240db3a8499448751008a24448828915244455217443a48796c90204db31b24368804d922245dd21771084879987964f3cb0db2b88047966b9893e4f,0x74a42bcc489366d4239890da9126cba84690ba5b6909ec3690ba79290b]
set_option maxHeartbeats 0 in
theorem s11l5_85:s11L5 s11d5_85:=s11g5 (s11h 19 1006 [0x2f0f559cce6b39e16a9329af0951a32b098b47]) (by decide+kernel)
def s11d5_86:=s11s 40 [0x2eda38fd20429776242e94481a2750cf2890ea5121636822890da5122a3aa02890ea15a5121b434ca2436fc2890f2e92175d14487909b485d0ad484f7490b65124a3a85ca427b64858da09b2436e2485d0f9485d3e76c5d3e7485d6c5121d4f2ca243a9e5bc895daed213d874a243ab0ea4f95ed15213fe242d88ca427fe4857,0xf1e3f089484f6890b1af9242e876a4]
set_option maxHeartbeats 0 in
theorem s11l5_86:s11L5 s11d5_86:=s11g5 (s11h 17 1018 [0xb5d44a62535da6a33b4d561310988cc26b]) (by decide+kernel)
def s11d5_87:=s11s 40 [0x1130284d67040509cc430f96d87c284b620284b1ac4020a135b0f8fc4140a139e2109426bc448220d78840409af108986bc4204e4f58842789eb14c27e21058d78840235881392f082112d882af2d999a42e943a42ea41252d8cfa42dda68fed2c7e0926e36e60490da9371773242e858a427da48fd22a2c6b123485d0cd485d,0x2ee2725e177081278bbcc278bb88046b101421026b]
set_option maxHeartbeats 0 in
theorem s11l5_87:s11L5 s11d5_87:=s11g5 (s11h 31 1024 [0x8145f2204bc15bb22033ba518fc159922038948c408609101d36674a4c650af82b3e4406080cbf2201840508081]) (by decide+kernel)
def s11d5_88:=s11s 40 [0x620325094d620324bd4f420324b1ac417a97840df8409b840df9637081bf2876b5128527996942978a142049e78a1024f0932852b94296279e29627849f02b8832d2f080cb2bcc6c50ce2013628832cb2c4f045964f38596572cb08127cc2cb2788045966b2859657177b4f278bbbc993c5dcb13c5dc113c5dc844b62ee3aa5d,0x6d6589e6d65ea5e36b08127880bf08135880bf42735880bf28731017e58d620324204d]
set_option maxHeartbeats 0 in
theorem s11l5_88:s11L5 s11d5_88:=s11g5 (s11h 8 1034 [0x35a3e328d631]) (by decide+kernel)
def s11d5_89:=s11s 40 [0x1ac402f86b6231f880adf86b0d311f0d621d0409ac44c746b10e836ce62024dd1cc43a31d35887434e6b10e8604f421d3109ea63a27ba0db2b887458d621d02358874a8e620604bc21d0569ac34c43a35881992d8836d2d88b57278827d27bca8bc43ca93c40f993c2e441433a14daa93d0a4b13d0a4a15d0a42049e6d76a64f,0x8f81026b1133e1ac47c4793588f86426b10c465bf8c465b11f0b]
set_option maxHeartbeats 0 in
theorem s11l5_89:s11L5 s11d5_89:=s11g5 (s11h 24 1021 [0x105420a04130824f990923144110822f78820b79e0a95a8881e103c22072cc8c62d]) (by decide+kernel)
def s11d5_90:=s11s 40 [0xe650af3101433880480a20c45af93c418193d644a13c34ca06d99c40ae94358698828a9063be589e0877c9e3bf6ba4f1dfb5b278ef84093e60ef93c4021df358568ef93c34c77c9e22b6b24f1154f32788a962788a822788a8cc96c4544bcba22a3025e1150812788acc2788a86d95c45424cae22a2011ac4542b49e1a622a4f,0x8093045106202dc96202dca1ac405b93c4145410283104e650e6208bca1cc4145459064]
set_option maxHeartbeats 0 in
theorem s11l5_90:s11L5 s11d5_90:=s11g5 (s11h 53 1046 [0x3cce5aa1358e4655cf8956944848cc7393965595573e24a67646df964547589ecf2c8cd6623aaea131d5751f655acad555e73ebabc99d391acf9c91452cbcd5451]) (by decide+kernel)
def s11d5_91:=s11s 40 [0x24c205062024ed8ce62390409ac4049f239a748827b41012659061e620961e6209e127c8ae2391635881c108137080931c13b081c12c6e682101641880f52b880481120e604293c40208535882312f6c984fd82011aca24c95c41412539884ef279f88bcfc4a13cfc4413ed84a15ca06d84099e60499433940db2c67103424f,0x10d1012e6e58d105b1019a1026b1019a8566b273445758d1f880cd2c6b4e9104b682]
set_option maxHeartbeats 0 in
theorem s11l5_91:s11L5 s11d5_91:=s11g5 (s11h 38 953 [0x4244290850109c7a2884e3d14426084c3d544251eaa21284255bfa732f442408481100c21183f51093788441c3f4119108c2112c551084210841d08041]) (by decide+kernel)
def s11d5_92:=s11s 40 [0x3c41c693c117693c814113c4055823388042ea6e1015657102ea5e4f517a7aa227a7a8827db2a22ba20db08133cc0934467441b658ce2024c1224187988446b10d441b66799d09e2017435cc704f701b6571009c1ac404b8409b844c09737080970db3b080930973b080972c6e100825cd420104b9b8402097448a1016212e6e,0x81440235880ab0463101560b720c4021753508042ebb9159846e359c68bc116c93c11159]
set_option maxHeartbeats 0 in
theorem s11l5_92:s11L5 s11d5_92:=s11g5 (s11h 43 1066 [0x412dbe425c4906a3359d466137773242294c7ce94466b2cd5635eaaab6fa79e32b22bba89684c56613698cdf95098bbdfa5f92ef1]) (by decide+kernel)
def s11d5_93:=s11s 40 [0xf1d508126881d5081368a8881d53c9c98dc24ce4cae12625e5509312f2b8b084984099c41c995c40498979d6604987299e617693c816613cf24b13c39436cb19c4bcb1344bcb13c754b1353dc5e204bcb1b440ea9636a7b88278b084996338838d258838d0e53588045b26b10088acd620104b872a284049820e54188045da6b,0x978939747744bcba2a23aa5d4f917a7c882789784093440978409b44bc75cba204bc49cf225e1024]
set_option maxHeartbeats 0 in
theorem s11l5_93:s11L5 s11d5_93:=s11g5 (s11h 44 1060 [0xf9144397c8a5d28cd4886c10ddf22d3ea21c959518c434086610e021b8436087010dc21b3305e886a10d0310cc2190434086610c821815b510c02189c4885610c4218042b662bd1]) (by decide+kernel)
def s11d5_94:=s11s 40 [0x105bb751fdb98fc41d696c428396edc47f6de3f10a665b10f2e5bb6d1fdb58fc425196c429896c429797ada47ed6a3f4651130ce2262319ac44c1753708985f26b46510574f90e527cc2d927cc22b27cc0970e53716d880973727d88097371e4db393d3ec39436cce4561b6570970e50db3b1c987295c39436c204ce7921024f,0x2aa28f22aa10bc0055471e6de47f6ee3f10c4e5b625]
set_option maxHeartbeats 0 in
theorem s11l5_94:s11L5 s11d5_94:=s11g5 (s11h 12 1082 [0xd3a9614916a462c396acc262531]) (by decide+kernel)
def s11d5_95:=s11s 40 [0x71e6dfc7e49a14a577030e5db7d1f8c384b97b60c397410c38a36803c30e6d000861cda013f4ba0061c21f010c386370c386147c0030e18f830f2031f1e0c3863e3be862f2f9862f5bd8fc557a175c0aa974554214bbb0554ba0855451b690aa8a369815514754c2aa28ea8d628ba60554ae00f0aa9b40021553680155087c,0x24d0a72bdc18fc934c15ee047e49b60ae49a10bc398a4ba49a]
set_option maxHeartbeats 0 in
theorem s11l5_95:s11L5 s11d5_95:=s11g5 (s11h 16 1084 [0x19f5dc262138f8f7dfa1377e2efd]) (by decide+kernel)
def s11d5_96:=s11s 40 [0x9784d7a13c4d5c13c4d42149fb04d49e26a80a19c4d5d13c4d5b1433e21352789a85393c4d510a3589aa0146b1351828d626a608e26a609e26a60519d309a8a3389a8ab93c4d6c13e709a93c009a8a3589a842700135086e1351c88d6004d471ac4d42949e85a10bd71288ae49ae0af70e50ae49ae8aec5230baf3230bb70a3f,0x4185047a28c0608f3b0468608f3b0677b2f0638a197a40a1979e0a1]
set_option maxHeartbeats 0 in
theorem s11l5_96:s11L5 s11d5_96:=s11g5 (s11h 26 1087 [0x1271f6a942638e36f1fdfef19fbedf6ffbddfdbc71c73fb5c47]) (by decide+kernel)
def s11d5_97:=s11s 40 [0xc27211e5e62d28570971411e7a300823ccef3660aef363fa46023cce69611e5e04f823cdcf8744bd49f0479b8c3e08f3b267c11e76593004fec11e5eb8b1f820811e6e5dd085e3c1023cdc3825c23cf5b070479e401e1c11e8900b023cf23960479e400e0811e9800087047a256047975604796c00878e3cba0c11e7a0cc565e,0x21063d420c72f028418d709e176e3c7f71a3f09777f2f11884797860423cb]
set_option maxHeartbeats 0 in
theorem s11l5_97:s11L5 s11d5_97:=s11g5 (s11h 44 1087 [0x3b8f11152f1110222202568156c53316de3d854e658f146cd2b36ad671444208861d4554c5ae22195c53114c551108a2afbf8bd7d751c7f591569551d7b4e23]) (by decide+kernel)
def s11d5_98:=s11s 40 [0xe040c8a781030c4c3c41d27bc2912e86abc2e98b8f395cacde13ee5c7ef060cbc2b285e57785725d78c5e5db951f827920d6f240c3cbc27f27bc08d2b87ebc2b8fe85196dd7c316c8b4316c10638519aee4c7f7223f04f028cd2d1e0519e5e040a33e1368f5e13697413c0a33580781467926d1f823610c6b050831a9a420c7a,0xc62ea8e7d83178121786359e7818d6f035cb609]
set_option maxHeartbeats 0 in
theorem s11l5_98:s11L5 s11d5_98:=s11g5 (s11h 55 674 [0x11416e694dc9a729fef4889abf35eeca54a227844e089eae2272f4d49bf22242be09c32131120222844d3e8a2250444089a11249c44c08961118225044608922e15f45111dd87c448088c111c22315f97c7cbf888a1]) (by decide+kernel)
def s11d5_99:=s11s 40 [0xe05693de7c2dba785b781365e0b9784f7839a5e04f051ade0c1479a4f09e61e15d33c2b827838d2d1e0e3cbc2d32e827838d7e1e13ee647ef021637027810dc10c5cbc118ccbcc6210bc85e10bcf020c3e3c1c10f81d6f09e0833569ad17c106358278186251424209e064518882786b0897818d619e0cb6f03723c820c62e6b,0x3176332bb63bc27bc0e72f318a1795de1b7979]
set_option maxHeartbeats 0 in
theorem s11l5_99:s11L5 s11d5_99:=s11g5 (s11h 53 1104 [0x4c6635fa35f115c516be4eb382d7cb57335098cfa652923a0aeb2bd2ad7c99673509d7ee26b6fad7ef46bc02a3182d53e738054570428bbf79f04abfcab]) (by decide+kernel)
def s11d5_100:=s11s 40 [0x1ac048ac7908dac570fdac570023218d6233209e0bf063180fc18e7fa415c17e0c6b69f831cc567f15c3a400639874c82b82c018d4d30063d00c018f40b00635e0905d7824a5b19f785bba31fdd08fde0a397442de1742c5e13de742ebc705d78a8b1aee7c7e112f09ed1e1635bce45d781da5db9d1fbc25b2f5cdbc27bcec5e,0x7ec8ac7526d905d0522b]
set_option maxHeartbeats 0 in
theorem s11l5_100:s11L5 s11d5_100:=s11g5 (s11h 40 380 [0x8c04e2308460088c093422e86223844608be116c1260622e045f27092c64a88ba22d7b511445e08ba11709c45b779c5ffebad3d5eeba7cbdafd]) (by decide+kernel)
def s11d5_101:=s11s 40 [0x186244c243f4319c13ce86358468618639c82550c6b3d2031ac013f86358008d0c730fd0018e60a4065c8a901862e4c13f865c6e3090cb8dc11a1971d83f432e3b061865c7a43308d2b846a1895c1063c835863c854739083a4f0d5905d08d1e72b959c827848c82dc82b92e8ac84695c14814d359c1862d86bd62dc808dac75,0x3408d0c731a90c5e0520234320e404686189127f08d0c6730908d0c670fd0c58ce1fa1861cc3f41480c830fd90]
set_option maxHeartbeats 0 in
theorem s11l5_101:s11L5 s11d5_101:=s11g5 (s11h 63 1121 [0xb849566333ee17b95498c22b0c2c24aee28c4e66308abb4a21384545e7d849427d90947df0a2b4e693698b76b12aa4e2651498f5c7a2dd2c48abeb962351e84c4269c4e6d1]) (by decide+kernel)
def s11d5_102:=s11s 40 [0xfd7c577a10c4f052030c4a284841480c8a0419abcd63d218963d20831ac7a64063598882906b1e90c4f79f0c5b0899018d7203723cae6862d8fec82d916c80c794619018d611a182a4e611a18b19c104686318208d0c730411a18ce11a1861cee9423431cdd046863995a846863b0d4846863b0b384695c10468635846865473,0xf4835809010f4014483d1e904f000a41ac04818790011a570fd00577c4fe4f7c11a570]
set_option maxHeartbeats 0 in
theorem s11l5_102:s11L5 s11d5_102:=s11g5 (s11h 73 1138 [0x2408481460bd1201d8bd6305120118afbc7192b447808fe11f823ba3e23d20c511f5d8f88f88356195efae2288f611e9072f60f529a4fb99f7ae22c20b08a88f21921611592953a4d54c24a53ed4ddf577d447808ee8697ba511d423a1c957155c55eed5a23b047508e81]) (by decide+kernel)
def s11d5_103:=s11s 40 [0xe10c762b70c5e001c218f421720bb7563f7a1178f4c827829088d6163209ee24175e7c7e113209f239174120906bba91f856c827916c82e9168c2d829030d7e2413e404596ee9c7e8c3209e082348e11a30ae0a404699e40468c3a93f84691c9fc2349e1fa588e1fa30ae1fa0a419c3f640c3a98487e91cc243f49e1fa11a57,0x2b261e570461a18d61c20831a83843143b1c]
set_option maxHeartbeats 0 in
theorem s11l5_103:s11L5 s11d5_103:=s11g5 (s11h 32 1154 [0x15b3102a7e6f84e1f519aca673e84c7df4e73a5d47af8abb6a03c007708c0770c6b6bbf]) (by decide+kernel)
def s11d5_104:=s11s 40 [0x28760030618f42b210a572b92c4f4057257bb52b9278acb62c676c572573951bb63952b8ac8c2c6bbb31f8ac85395de9c7e2b260af7623f1599c571590058d775e3f3bb0c5e0c72a575871b8214d146bbad1fbd28fc118793c118693c10614d288316714d2b95d8a695d61c315c35c534b6f4a18b629a572577a31b8230f0c6b,0x2b30c7238488628731b70c5b4710c72b8c186]
set_option maxHeartbeats 0 in
theorem s11l5_104:s11L5 s11d5_104:=s11g5 (s11h 24 617 [0x13889e1238246845c278a8f2a78a246048c0916e89101228149844e04d8122422d9384d60a4dd1]) (by decide+kernel)
def s11d5_105:=s11s 40 [0xd52ef80c72386086395e206a95cfb4312cfb431c31acfb4313eee431c31cc1360c70c837a90c5b0c70d72d8041d0c6b0418a44d60031489e4106a863586a865473001aa18f21883cbc5079cb19c34ca0f399ce54a15cc0f395eedc7e0079cb1acd347e926589e2ce3ce5734d0c5b0d51e72bbd186395cacc31433959800c6b,0x21c18e6bbbb1f8229127802912e820d52786aaa2b86aca2b86a8a2e8]
set_option maxHeartbeats 0 in
theorem s11l5_105:s11L5 s11d5_105:=s11g5 (s11h 40 1167 [0x14a652529ee2a2bc7142601c840392be1388d5e3578d538c46a1389157cc4aa2b3379bc2636f09971098cd9c94d3c091]) (by decide+kernel)
def s11d5_106:=s11s 40 [0x280020819140020618980009406450050186260f06b93c006b963580041ae6b001ae30f21ae10bc0835c31ac310b96c32c2d820c14a6b167d0571b90c5bbc11f8a8862dddf8ffc062867882ce570c13e30f21821861e492c316fc000c6b0c24e5b16b0c5bbbd0c570024218f424618e570b90c723bd48fc10638a358638a5473,0x1e0c28d60290635803018e69800639840d40dc7820637000818b2]
set_option maxHeartbeats 0 in
theorem s11l5_106:s11L5 s11d5_106:=s11g5 (s11h 26 1173 [0x4fb3a28fbd3e9f9cd46623329bba7c2633298ae3f582abe135ee0ab]) (by decide+kernel)
def s11d5_107:=s11s 40 [0x803ca03229406b07a9ca031e8006bd035803c1ae6b0d7b05b9c1ae5b0d7085a001ae10f41ae10b6c035cb60035d71e8006ba83d06b865c7a3c1ae18d61ae1031ead062580b418d768313c106b06b9c0831ac0060c535820c18a6b000830c4a280090820c8a0c18a4f0016218d603a063c807018f21120031ac006e4790c31a5b,0x3c1031a8f040c7a007820645040de8f41061031e8f040c6b0eb0018d6c0f0635]
set_option maxHeartbeats 0 in
theorem s11l5_107:s11L5 s11d5_107:=s11g5 (s11h 40 584 [0x4815793928644a0094a128c25202e30e731ce638946128425004a20942128024c927ee9349a19127c138ba158849c742b1093c1140ee3584941]) (by decide+kernel)
def s11d5_108:=s11s 40 [0x3d6571eb5c5e0c6d25b29d0c5b001851cf22160031e4031a96deb4016c012d863d006cb2d9e0d60d632e0031ac0760c7a00f025b0dea81ac4dc0063584186a06b001ce18f401b24b67a706358036f0c7a0015a18d60026c31e8025296c00b396c2e4006358ec862d801cd0c7a005765b00f565b0c4325b0818784f400206a08a,0x9832e3b020c28a25146031449d810f58635821eb146ba43d64f303d6574c]
set_option maxHeartbeats 0 in
theorem s11l5_108:s11L5 s11d5_108:=s11g5 (s11h 37 583 [0x4ae095848944ad087a0d751f12b19fc35b27c29922ca255aba38a91289560a6025304a9095412a825104a5420a254a105129025404a704c71298389421]) (by decide+kernel)
def s11d5_109:=s11s 40 [0xe810538635820c28625142420830a455a0418d76830a3584486146b30182a4e66031633980418c66010639980418cee8c0639980c30e66031cc9d86a4c063b3d3982b980418d66032a39b43018e6601061483a460319c21cc0633a60c58ce9830c39a60418520c21d30633820c2ae6b041852e45520cb8dc10e1971b8c065c76,0xa18395cc94b13c119293c1192863584d86187a167185b1cd0c30f457630b61f78031]
set_option maxHeartbeats 0 in
theorem s11l5_109:s11L5 s11d5_109:=s11g5 (s11h 55 299 [0x4ba47c4b947c4bc08f612f1d12d025984b1097612d41150294052812dc25b04ba097209d1a242d4056a0ad425c34cb44b7096c11c825a84b4095ecfc294096612b814a04b2095e12b825884ab09600ad8098a3e3d78ff44af05681]) (by decide+kernel)
def s11d5_110:=s11s 40 [0xb393c59d515d00b395c10b386358b38654730ad167278698b393c313e93c59e515c2e43143385f8628730c90c84a6b0c90c58d6bfa50ae83e589e39a18b1b8aecb13d015d95ef0caec9e1832caed8aecae09b0628836c2ce573818284e618a0509cf1064a135e22410c6bc4c225b6110c5bc418b1af1020c6b0c4225b3860e57,0x2b426c31b834c26c31bbe04d863d3a09b0c7a1670d12b8678b395c59cb13c10]
set_option maxHeartbeats 0 in
theorem s11l5_110:s11L5 s11d5_110:=s11g5 (s11h 20 1116 [0x98672559a5130826084c00cc4c1098019897c09897e12f4f3a897c12f425922451]) (by decide+kernel)
def s11d5_111:=s11s 40 [0xb70c4b0b70c50d616e189e188bca1cc31454590609006288315d0c50d61a618a2a41ba0c63a6b7434e18d6e8331b9e8455d063d3a60f2db07862dba0c58d6e810635ba0ca8e6e82b431ac34dd0635fc2b50c7a7456a18f413618b1b8104d86350209b0c6e0c3325e09b0c3327a09b36d0c7a0c3325b0413618a22826c3145492,0x7761b91e9ddc316c3cc312c3cc313c3722c6b0418214d7b010635862824a7328c6a570c3424f0]
set_option maxHeartbeats 0 in
theorem s11l5_111:s11L5 s11d5_111:=s11g5 (s11h 43 1220 [0x949606581965358dd7b312cc6b2a2894c6a63bfdf4c08b33498ce045298bf918c94739a4c766132d5460c54d3182c04bd2602580962451]) (by decide+kernel)
def s11d5_112:=s11s 40 [0xaf1c7f78a3f0ab0418c61560836e41820db874d140915431af306dc6b0446a18d598111a8645024e70c6b048da18d409b1431ab3090863518886dc6b1213110c6acc46a18f415608319c122a93c111a8637024e72786dc3126e048da18dd9848431b82ac315c3cc3223582e818d609c06358668642b35866862ef3d066862c6b,0x17638f2c4a18b779a3f0c75a5b0cbe25ebcb1fa99862da98862dde48fd05c317]
set_option maxHeartbeats 0 in
theorem s11l5_112:s11L5 s11d5_112:=s11g5 (s11h 60 1228 [0x6bd4ca6325aace0b59254633098c9cb29ac92a9f82d64c5193563e9f93547a3392563f467e4d29f734a47e4c96b25a8fc9bfe3252c94bee605509f7032d78fd7e8c7e515753292c691]) (by decide+kernel)
def s11d5_113:=s11s 40 [0xf617630ea23e30ba3070cb6082ec51b42ec86c51e447c2ec51e6905d8a36980bb14754c17628eb7a228ba43628b623e28b61763051e401e0bb3680041766d00176386790017653e790bb085c0017610f80070cb600a7cb6002ec51e42ec2178105d8e3685d8e21b3c8e1c32e88f8e2e88f85d8e3c8ebcf2e88f8e2d85d8e1879,0x8f90097447c217847c70cb623e53e5b0417630da3070cba1763070cf217653e30f217614e30ea1]
set_option maxHeartbeats 0 in
theorem s11l5_113:s11L5 s11d5_113:=s11g5 (s11h 24 1238 [0x76b8acda6f3e8cc262efce6f329bb8cc7abe8bbe2b]) (by decide+kernel)
def s11d5_114:=s11s 40 [0x5e082365e041764366dfc176436750fb0bb21b3a820bb1c33690d8e19742ec86c70cf2b2e1763866d2bd0bb1c33aa60bb1c33a88fa3985d9b447c105d9b447c86cba23e1763867911f0bb087c0417653e6d11f29f2e88f85d94f9e42eca7c86cf253e3865d043864f5971c32795e8e195d30e195c86c70cb623e8e64f11f044f,0x211b368411b2e00082367c017a65d043846cdb0846cb8087149e30714ba516b324f28b044f28b185d28b1c5d28b08]
set_option maxHeartbeats 0 in
theorem s11l5_114:s11L5 s11d5_114:=s11g5 (s11h 39 1246 [0xc27d1e884c462de84ebbbd718d7ef4a673098bbf09bbb4fa2efafaefc6bbbd7]) (by decide+kernel)
def s11d5_115:=s11s 40 [0x3c800b324f3c859842d000b3087a0016608d600804ba0093cba002cc61e42cc21782cc91c71ac710096c2cc70e29e447c2cc71e475eb96c2cc10e358598e14790016638f2090d446cda0846c714da86a38a5d28b59911b369458211b369458411b3e145a1a974108d9b89b4a2cdc4ba0846c61b6f546174108d8a36803c2366d,0x40228b616649e28f21674851ac2ccc0a39a60b314730b30428d640228ba1663051e401e0b335800b324735800b3201]
set_option maxHeartbeats 0 in
theorem s11l5_115:s11L5 s11d5_115:=s11g5 (s11h 39 1254 [0x4a44f009e077fd21227504ed3b89dc189dee89dc13b5d7713b0359d7e89d877c4eb0c4ea7444e90c7a274866313a1d1]) (by decide+kernel)
def s11d5_116:=s11s 40 [0x6648e6b11f0b32013c88f8e296c47c2cc21e82cc91c93cd623e16649e7911f24f2d92790096c2cc93c714f2088049e48e4024f0b3044026b2471c527859821c5359008e297447c91c9e23e16608d60893c9e48e49e4f0b30449e6b11f24f2e8599238c358598c1c53c88f8598c3cdec8c2d85982186b0b3247146b0b32011479,0x251085e044a21ee6b081ee5e251319278599239009ac2cc91c714d616640238a792011c52db6a8598e29af20598e29cd30598e29cc47d1cc2ccd623e1]
set_option maxHeartbeats 0 in
theorem s11l5_116:s11L5 s11d5_116:=s11g5 (s11h 35 1259 [0x2bf5dc4f609eced7ae3e89e613c827a84f53bf13d0ee2773a27a1df13cc2793bd13c43aeee2ef89e213bdd1]) (by decide+kernel)
def s11d5_117:=s11s 40 [0x9aca842343dce698a843dce65421ee6326b2a121b2d928ace87b9ac944207b9e89443dcc64d64a25425b2513712dd20f7146b301ee28e6983dc51cef74516c107b8a35803c1ee6b081ee5a00103dcf402f6cb600107b9ae107b9683dcc6451ac007b98c9ac115093c115087b9aca84c649e089449e4a2b3a4f251145b2511c5b,0x129cbc3929cbc4923051acc1248a33a624914670049228d6492109c0092421b800e24935c224927150b6b87b]
set_option maxHeartbeats 0 in
theorem s11l5_117:s11L5 s11d5_117:=s11g5 (s11h 44 1241 [0x4ff09fcb7bbfed7ed713f827e84fd4bc4fc09f877fd13e827dba27d84f73b89f413e427c9dff44f8744f7744f83b89ec4fd13dcef9ff5debd71]) (by decide+kernel)
def s11d5_118:=s11s 40 [0xe107086e044ba4f25dbe12792e8e296c97486cba789749e4ba28b64ba30ba4ba10bc23e789e7ea389e20eb0ba38974ba20eb0b638974b638b84b63899cba0a10839ba10e48839b80421073d42bdf2f42107187a0466a4f33521b2d803352e803352d99a8e2974cd4616ccd451745ac41cbd10974bc20e5f65e4a7185e4a7145e,0x1b74013c01fa93c0170974013396c108384375f1842f1]
set_option maxHeartbeats 0 in
theorem s11l5_118:s11L5 s11d5_118:=s11g5 (s11h 46 1279 [0xcddc26464dcd713f2ae6b8eccc49f9572effff5fb5d39b9498bbe73698d7ca4c42673199e93f2d316f6d177d6131]) (by decide+kernel)
def s11d5_119:=s11s 40 [0xc05291e2780a533c40414a67897ce5724b1f8e09f187924b1c5b21d1f8e08b147921d1c5df1089f0822cb612308b70827cbb08304ba2d7a0bda0becbc7ea309e08b849e5c26e25b11f2e12e9fa8a279708a2e9708a2dd23020e67044ce4f267185d267185b267be5279339b995c47c99cb64ce6e25da44ce4f304ce574c4ce57,0x2fb2c4f045f64f2fb17927f82fb2797d8ff]
set_option maxHeartbeats 0 in
theorem s11l5_119:s11L5 s11d5_119:=s11g5 (s11h 16 1284 [0xed5f19cfa1319dbc7932b2a27abb7bbf]) (by decide+kernel)
def s11d5_120:=s11s 40 [0xd1c13e24e791dd1c5d1c13e78e795df1c5d5df09f2e8e09f17936f81c13e6d1c13e116790911c13e790418238da2a238bbe030471b430470459e424430471e7c0e28670911c50e71062cae73c0e339c0911c73882be571c24e5d16b1c5d880071644801c1167988b0bbe000e358e1272d8b58e2d801c13e79391000e48c4585b,0x3911c5b39108b2d8e08b17935f81c1166b1c11658d60870459ac6dc716c704f9636821c13e6]
set_option maxHeartbeats 0 in
theorem s11l5_120:s11L5 s11d5_120:=s11g5 (s11h 30 1288 [0x189b32a2f311884c662d17984c66b1988cc5634e3329ada31]) (by decide+kernel)
def s11d5_121:=s11s 40 [0xbe000a358a1272d8b58a2dc4082f26ef0109d13c0437440858dd10104370408b2f048842f0409f2f060842f440850ec722043b76085e8823a10ed1053c21dbc00086e881281ba21e086e0824e5e16b085e01d8bde0213fc00506e5024e5e16b505e1ab1c4f1c73a4f3511c1166b34f1c1166b1c11624e791b91c5b1c11666e79,0x1e0014338b5942b9cf000ce705acae3049cba2d630b]
set_option maxHeartbeats 0 in
theorem s11l5_121:s11L5 s11d5_121:=s11g5 (s11h 49 1303 [0xb69acfcacc6b8d7299cd26d3e8f46bd7ef6bf57d15f46bafa35c275fbdae3d5d71c7d984ca6b]) (by decide+kernel)
def s11d5_122:=s11s 40 [0xf88003c4d6dc2009e01b7c9edc624e4fbed127278ee89396c6e449cbbd849cbc24e2f24ff024e4f127a04f3c24e4f1f7a04f16b1f9dbd027800e72f0b5df593c5aefa49e2d63ea5e16b17927f816b278b5d0279e16b2789396278b596278d58027c4b44f0424e4f16b044f0073a4f8818a4f005fa5d003725d0079a5b003ba5b,0x7362f007364f001e24b001e24f887364]
set_option maxHeartbeats 0 in
theorem s11l5_122:s11L5 s11d5_122:=s11g5 (s11h 57 1301 [0x52c0a54147c28d0b8a5614a428f05190a6e4fec527278a6a14c85c51d0e28e05360e29b05350e29a051b1700dc02005330a6814cdd1c5320a641e26298873314bc2978bd4c5260a6014bc297062928629686531]) (by decide+kernel)
def s11d5_123:=s11s 40 [0xdf893c874b13c874113c874a15ce10e95c87461748745e49fe08749f488749e10e43a4f0873752782337278c3372ef833727f8304789e0c19e25f795e2180467301165730122573013e57f060519cc0458a399809114738948c19c874c15cdd4c15fc2614674c11628e69824451cc21e22633a621d2bf87c4f7c1165b0917c5b,0x52091146b6e5144f08708b146b087091146b21dbf32790e]
set_option maxHeartbeats 0 in
theorem s11l5_123:s11L5 s11d5_123:=s11g5 (s11h 35 1336 [0x4f79c4c0374cc6de4e484b469e01b85648dbc7ffede20950479fdbc12a08cca6311d63]) (by decide+kernel)
def s11d5_124:=s11s 40 [0x513cafe213c6ac513ce74513cd4422c51acd3c22c51acbf422c51e46e4516c6e422c51e422c50bc9afc0458a358458a2c6b0411628d637228ba12228e7cd61227ee28d636e28b669a1225b34d145b091142f26bf012228d612228b1ac10488a35f82828ce1225051cce7814673812228e7e060a359258a2d9e38a2dd208b146b,0x125942b9c24b2b9258bc93fc12593fc6027e009f2e860e02e8a0f12795f8bcafc]
set_option maxHeartbeats 0 in
theorem s11l5_124:s11L5 s11d5_124:=s11g5 (s11h 37 1301 [0x2a5853f1715102a185420a5014f429d85280a941514296853e0a60b98a2e1528f3151c2a485480a8e15182a0853c0a8a21545442cda673150c931509b31]) (by decide+kernel)
def s11d5_125:=s11s 40 [0x9c2752bb60f127dfb8fc28422cb7e3113efd47f8822cb788244b7104e4bc303c4971060789ac6ac613c61ce93c27c616368209f186d3cd09f18791dd185d1dd09f187909f182f26df013e30da3ba30b618230b1b410608c368a88c2eaff8609757fc617430460bc9b7c0608c36f82830ce1825061d4e78186724b2c4f044964f,0x5fc8fdd04596dd04896ce07891ce0d591ce04896339c09139f33]
set_option maxHeartbeats 0 in
theorem s11l5_125:s11L5 s11d5_125:=s11g5 (s11h 21 1356 [0x1bd66a2466f09a7139a4cb84ca6b3852f2462c84d6b]) (by decide+kernel)
def s11d5_126:=s11s 40 [0x7933f80912867f013e50ce08304a19ca13a95fc060943384885694338568609433ad09423c45a12867882ba50ce1a612250ce5261165729309f2b822932867293c012867297fe57f052650cfe3e1433848fc2873bfd2857f0e8a19d834a15dd0489439869c474677452657f013650ce52613657281e24fbfb1ffc08b2df8744f,0x220d59433c40b723c40b72867f05022cce12250b19c104894338489439f338489fb9433848941]
set_option maxHeartbeats 0 in
theorem s11l5_126:s11L5 s11d5_126:=s11g5 (s11h 28 1362 [0xd7e6f19a4cded358cc5632984d27afc2636f8ebfd7eb09dbe36f8a7]) (by decide+kernel)
def s11d5_127:=s11s 40 [0x79a1165b1dd17927f81dd278ee84596c774244b6e0304bbb0304ba4ea58964ea88b62a380a4f151c03278a896258a896278a882278a8a22d8a8a02d8a889c97854541783044e4bc1821e24f1ab0c1278dc8609746dc304bb109d4b1ac9d422cb62a22f24ff02a24f882a258d62a21165b1510912d940f123c4281e2671ab2847,0x1dd3c72d84f87893c6ac27c9e5fa13e5d1b909f2e84f9e79746dc27cba]
set_option maxHeartbeats 0 in
theorem s11l5_127:s11L5 s11d5_127:=s11g5 (s11h 44 1369 [0xac6999bd24a718c04a0c753158401f85620ea63332318ac253d403f0100b99bc55f0ac015782b00634e2af855e67e3c9ae9498aba157026f]) (by decide+kernel)
def s11d5_128:=s11s 40 [0xe0a93c6ddbac9e36e589e36e089e36e2925e1b7505e1b739f278db9fb93c244524bc1221e24b1ab09127f83cf278db8bc93fc0db93d107893f04c7fe3a13fc3827e088ffc04293fc6c27c41492f7409f2eb809f2ee078fc27c214bbb027cbb81a3f3cd1272df609f2f0eee0593c7770249e3bb80e571dd30571dd2c4f1dd044f,0x3722f24ff03724f0479e4f3f73cf278db]
set_option maxHeartbeats 0 in
theorem s11l5_128:s11L5 s11d5_128:=s11g5 (s11h 33 1329 [0xad2edbc567009215a1da78c5686e6a38ace18aca15982b305590aca97c62b285644be2b205640ac601016fb7b8ea731]) (by decide+kernel)
def s11d5_129:=s11s 40 [0xfc96c612f96c29c6c4ae606c4ae0097cb600fe4b636210bcf5e1e24fc210f127e0f87893cef43c49e3561e24f1abc1d278d5e0d93f0646ac9e35782e4f4f708b27822fd279a897e93cd4449c9e69e24e4f2fd1272ef608b2f0dc9627821b9279a88dc93cd3c6e49e6a266e4f1b93372e84587892c22c3c49e3561164ff05fa4f,0x119e1193c8cc113c8cc9dcba46610bc466c724f23325f2d9fca22d9199]
set_option maxHeartbeats 0 in
theorem s11l5_129:s11L5 s11d5_129:=s11g5 (s11h 31 1385 [0x2bbbd7ed74f5c4276f09f6b8f625cbafa6309d491994c6debd9b491]) (by decide+kernel)
def s11d5_130:=s11s 40 [0x600444d4cd6004449dcf20080cb20044480cf20044421e800888235802772e802032e801111879111085e1110438d6e0a8cbbb0a8cba090dc9e95384e4f4a9044f4a9085e2a3085e5a3178d8ad193c6c7a175c0d89746c4214bbb06c4ba362dda4f044be4f444be5b404be5bc2525f279825f2ba4592f95d8e497c9ec764be5b,0x444d4c61af0a4616c44410c3588882146b277145d30222570078444d]
set_option maxHeartbeats 0 in
theorem s11l5_130:s11L5 s11d5_130:=s11g5 (s11h 45 1393 [0x3e13e8cedeb099cca6d1ada530f8d7d1098cc62330ff6bafb5c75fb5c427d8fdb7dbc6df2f1]) (by decide+kernel)
def s11d5_131:=s11s 40 [0x17f2d8217f146b00785fcd601bbcb6005fc21e800217f3582535278217f535359817f2ba558227a55842f2558217f358bf842f088fc2dba1112d88885096f108896c113b93ca13b975b13b974d4c9dc9e222089dcd66a686e4f1110486e6b2774372e9199a993c8cc44411ac110193c80ca174d4c80c9e2220880cd64664065d,0x581be5b047a24f007a25b3d1c2b279e88c2da1ce82f1e8e82f3a17f2de2]
set_option maxHeartbeats 0 in
theorem s11l5_131:s11L5 s11d5_131:=s11g5 (s11h 35 1396 [0x4bda2c0ba2c185820b0616082c03a2c0ba2c0bbae2c005800edfd15f5d15f02bf075ddc57f08aec15e42bf857f0afc1]) (by decide+kernel)
def s11d5_132:=s11s 40 [0xc2179ed4a15d4df0c49ea6e589ea6e5ea5e43b2c4fc2f43b27bd9a1d95c621d96c021d96c03d896cddc217801bb8e3c8a486f9784e437cbc0829c37cce098f49e60106f99e9180df3382339278c3392d9ba99c95e919c93cc19c95d319c95c019c96c1040df37616842f1e081be6e439044f3c8724f439085e2333c4f581be5d,0x14e4ba01edcba58210bc00b0471e70cc5e7a65061d4f4]
set_option maxHeartbeats 0 in
theorem s11l5_132:s11L5 s11d5_132:=s11g5 (s11h 20 1400 [0x7dae2c2075fa2c0857d345801cebf45830d7ae3d7]) (by decide+kernel)
def s11d5_133:=s11s 40 [0x7f409ec7e10bc787d49ea07d4bc317a0afa057cae007682c89d0b0ba7000ed091d0b0b7a0294894ed0b416370285a0dd0b41ea9ba10e4e83742d087e768487ba0ed0b4143b1c85a0ec021683d422ff2f42d014a7612985a0ed0b40c3d003552c6b355085e53b2c4f53bc3527a9d9779794e4b13cb0461635a9c8a2e802c12c6b,0x1ce10bda0250371ed010dcc83409ec8210bc7875c9ea075cbcc]
set_option maxHeartbeats 0 in
theorem s11l5_133:s11L5 s11d5_133:=s11g5 (s11h 25 1412 [0xad2384f748e33ad238f6b88cc631ed0988c2629e31]) (by decide+kernel)
def s11d5_134:=s11s 40 [0xbe4b6c8a5f25b3d7085e3d72f92d9d0a22d9eb9d096c617c96cc0ad8a3aa615b1475302b657002b65f279002b674279002b610f800be4b600e84b60056c51e456c217800ad8e3c85be823d231a0ce10e9b419e91b993d31b995c21d90c9e6190caf6b413f406293f4042c6e05a021bb404287639a021d84774043b0a7e80876,0x15be85d15b705dc391fe1b8fc56c214bbb056cba88be4b68]
set_option maxHeartbeats 0 in
theorem s11l5_134:s11L5 s11d5_134:=s11g5 (s11h 18 1418 [0x13ed7109dbddfdbfa13ae2d59b4fa3d]) (by decide+kernel)
def s11d5_135:=s11s 40 [0x8b23f64928573017457c571fb238a2db248a2de2a8ff14c7f8a23f301085e1cc8e5bc4f1fba2212de268ff111096f12c7e60884ae0021109e8037896f124884aea3610bc10884bd88e3f21f745bc451fe221f2de2190f95c87cc15c010f843d10f842f382532ee208ff61299770fc7e0021299f118c2178212997b0f47f8763f,0x316c7f]
set_option maxHeartbeats 0 in
theorem s11l5_135:s11L5 s11d5_135:=s11g5 (s11h 20 1421 [0x3f7fbebdbeb84c6dfdafdb7dbebf6bd7ed7]) (by decide+kernel)
def s11d5_136:=s11s 40 [0x61e61602f52844f3108ae9a115e13e2f63a8fdeec7d09eecbcc9a14a4f84c9a4e84a7a5684a7a5e64b0a52b8be8a49785f5616c04217d3d6398ff1c47f8de3fc6d1f8bd8a497b1ac7f8d23fc671fe328ff18c7e88230b661104ae99104ae01104b78c210bc2f6b0b60210bd9e803dc96cf64217a11ec97b17c7f8ba3f3017057,0x108]
set_option maxHeartbeats 0 in
theorem s11l5_136:s11L5 s11d5_136:=s11g5 (s11h 20 1422 [0xf8cbdbb7b469c63a74e3bbeefebf5aefa7]) (by decide+kernel)
def s11d5_137:=s11s 40 [0x43d0084a0f47a113c0422c6b000a11ac9c47f082178725713c4c6113f2422b85ac22bad28e278b4c21c6b010871644c2585d0039238d709616e10de96e16e2e8e485293c2950fcaf091d49f092b4bca7f089e17f08b78ee3f12943d2bc27bd2f420a12dc20852ec2187aa6b8439230d7088dc61ea160187a8430b1ac142186b,0x9c4b60169cb60214a3c9c0108f2021]
set_option maxHeartbeats 0 in
theorem s11l5_137:s11L5 s11d5_137:=s11g5 (s11h 37 1422 [0x94dad19bbe1f232befe21f1c6136fe335f6b81a8017c131c5a3098a7098c5a231]) (by decide+kernel)
def s11d5_138:=s11s 40 [0x48211af6422e8b4c2258b4c227c2103278e4aa193f206113d0fcf549ea8687e57c7f844f1b5845b5413d527c21d52e8e4a1e93d5050f4af08aacb708bb4ba0a1563588cc227fe84570e984571bb845b8415a4fc7d1fc209b2f05cc227864c22de3d8fe10df97b1e47f08734bd8a116c042a06b007a11ac0423d53580843926b,0x10860cbc113089f9063f843825e]
set_option maxHeartbeats 0 in
theorem s11l5_138:s11L5 s11d5_138:=s11g5 (s11h 33 829 [0x7167c2cf859e0b3a161d2fec72f16703166c9d38c59c0c59b0b3497888816382cd13e7e316616a28b2e18b321]) (by decide+kernel)
def s11d5_139:=s11s 40 [0xe60615ce181c75129305718b1fa60438ce9800e38a60038ea9857cae98615d30e28754c0071e457c7e98294ae00f0e359c0038f2b07601616c00e087a003941e80021c6b583f5844a5d5844a5b4ad2252f1b0912979efc294af08f6cbd9163fc891fc25a5278285b8db9814236e6845d050911ac2c6113f21c7f0825cbd90a3f,0x3038ea31660a]
set_option maxHeartbeats 0 in
theorem s11l5_139:s11L5 s11d5_139:=s11g5 (s11h 28 1440 [0x1ad2635b56315e7e3098cc6233298ac2607f062efbbe131]) (by decide+kernel)
def s11d5_140:=s11s 40 [0x93e27987c574cf8ae383149b687136d0e146d043910a448e38a2e90b8a2e9804385214c0c14754c0870a42a61828ea98c0e3ab40038f2b07a01617400e087c003941f0c0e1853aa61cf8eb68713c01e1c29120160a3c801c10526000e5029300010e14895828ba3820a3e0e5028f8b0616c10c146b003051e6905293cc021c67,0x4147a00a051e8002146b0060ae98015e]
set_option maxHeartbeats 0 in
theorem s11l5_140:s11L5 s11d5_140:=s11g5 (s11h 57 1441 [0xb6ee82626ede095bde304942db15fd9ca2da05b32bf16d42db05b50b6816b82d405b30b4e1f7efc5b20b628fe2d91df16c5dabf16c02d615ffbf16ac2d823f8b5477c5a90b5e16a0affb4e2d705a70b5e1699d16b423]) (by decide+kernel)
def s11d5_141:=s11s 40 [0x5d5147e252886577430b64323f19c0b63b23f001061f0028187c18b185b15f185b00b061e400e0831300072818981c1061e8728187a1291858d60829c71ac4a429cae38e3f0fb0038f242e3f0fb0a52b821d80d768513c122146b7028ba31a3fe428ba0900a358a28fcc0223980428cf48c11e91827a60428ce98c15c01e146b,0x38886575451b894aa29]
set_option maxHeartbeats 0 in
theorem s11l5_141:s11L5 s11d5_141:=s11g5 (s11h 18 1463 [0x6f63eb7a3ed3ac91994c26392adcaa2b]) (by decide+kernel)
def s11d5_142:=s11s 40 [0x35be0942b8433b2f3288fc2fca15cbfcb138bfca158017f979514294aea7e14a4753f0a527be1852978bfc294ac5fe14a5e2ff0a52bbe08df23c7e25338ae25200b1ac007f96c00769744a4217810e446b1290038b2244a561744a5616ce0221533a828dce28295d93c7e42a10bc42aa0bc70284ae082149e0910c9e88791a4f,0x38294b2242956174295616c023a8e358ae8e0a5]
set_option maxHeartbeats 0 in
theorem s11l5_142:s11L5 s11d5_142:=s11g5 (s11h 27 1467 [0x29c26311d709f4613cfc63d8fb18c7ec1ffc6135f47]) (by decide+kernel)
def s11d5_143:=s11s 40 [0xe087a1c1251f0e0e087c084e25e5f3085e1c1281b8f0e086e003821645000438222822c2f021c10d608728370e5088f4807283d0e5050f8d87283e1e1ca0dc007282c8a00087284528585e1830a52b820a594670b90a5238df85295cf05293c297d15c2052979405297b24c7e03e16c1742780e85d0495a4f1cdea4fc911c4f,0x1c10b1b810e086a043821e810e086e1c1151e9a]
set_option maxHeartbeats 0 in
theorem s11l5_143:s11L5 s11d5_143:=s11g5 (s11h 52 1471 [0x47f03f87349af3c1311e90328bb2a4fe358fe7a4e60a3960be8575fab035002f80fe01fc2d233119ac0ca7b2ac257cac263303f8b013873f7ebf414702fa1c14702fa1]) (by decide+kernel)
def s11d5_144:=s11s 40 [0x16238d601c0e3c844801c6b003b91e406c1c790038a1644801c51524403a1c79000874a449c0038b224e00043912007703c9c00395244e004039220310e3cac0a92dac2c4b58589e09612c12c2d82584f5888b6b1516da2c2da0585b5850bab25174e2c2eb6585d3a31faca04f3cb09e01616358004b0d60872c358e081527a,0x27021c6b000876e4480cc087224f0e446b0]
set_option maxHeartbeats 0 in
theorem s11l5_144:s11L5 s11d5_144:=s11g5 (s11h 65 254 [0xbb4173c2ee862ec85ce0bb0175c2e685d60b861770317542e605db0ba8172c31728d174c317482e105a137dffbf16842ea85d40bb417643e8b281745efc62ec063175c2e985d6271755da717502e985d20ba21684318b4217142e085d00c5c40b801]) (by decide+kernel)
def s11d5_145:=s11s 40 [0x400704949838007044c04585a001161e8704587a00f07044c00084e27a3c3821ac22c2dac2392d98d801c6b008d65b0eb0038d6c0f0e358028f2db0585b003945045003c394228728b07a9c3941e800e5129307000e509850b0b40142c3d0e50b0f40169d41e942c2d8e5010f43f23f1dd8bc52a3f1c1ce5e016871ac10eb06b,0x38250451e1c10d4787043d003c382228704f47a0831c10f]
set_option maxHeartbeats 0 in
theorem s11l5_145:s11L5 s11d5_145:=s11g5 (s11h 77 1502 [0x89d0939a4e3f8bc9872066a677307cd1fe26935f4c4a71fd6335819839ae44ac3e34a68cf7f0335fa2d099f20663ff5098e2c8b466138522d18c1939a4e04acfcbbe27a664fe4ab7932a43f26654b64c87e5484c67f3332b]) (by decide+kernel)
def s11d5_146:=s11s 40 [0x800f0e449c003bd244e009c39227000af9e400e15f3c8015f2dac0d12d867ac2dac285b38b0b792eb0b6b3254b6f9ab0b6b1f2cb6ae2b0b6b1f24b6f8eb0b6b09c4b6746b0b6b1f14b6b0784b6b2812c02ca06b3cb09679616c01e586b5960b6b3d16c20d616e72c2d805928f27002c3c803a32d9c1cb0f27872c358e083c27a,0x3b238f27000e0d1489c0cf0039227000ea0893]
set_option maxHeartbeats 0 in
theorem s11l5_146:s11L5 s11d5_146:=s11g5 (s11h 61 1525 [0x1ab96b4ac9d93d25a46236afdf8d6b1b091188d6d07a17656524fcdb979c4fdf8e7999fbf19493f22358c5653472353f7e28646662d6d191]) (by decide+kernel)
def s11d5_147:=s11s 40 [0x160f9387283e001ca0b22000e5059180010e508c003942a4c340039426142c2e0050b0f83942c3e28585d1ca021f001438e3c885801c797cf005b00dee5b0038fecf400712d9e80663c391278758358cb801c6b003f25b00387fcf4007763d09b801c6b0052a5b003839cf40070d69e8f4e1c6b0015a38d60062cb600f0e9489,0x8b0bab08e4ba011acbac000e2c890051e5d60b0ba00728a08c0078728460e5]
set_option maxHeartbeats 0 in
theorem s11l5_147:s11L5 s11d5_147:=s11g5 (s11h 72 1521 [0x1a92fcabda7892ef8c3e8fe31086200c3e4f0e46133beef8c24187030b861e0c3a186cce461c0c36184430823f8c3477c6150c321860ef8c28185c30b1df67230a86140c261848308a1c8c2077da230106010c60008c1e18382ff860f37e62ff060e0bfa17f0b68bf617e830685f90abf]) (by decide+kernel)
def s11d5_148:=s11s 40 [0x2eac2712e9d1ac2eac7c52eaca04d00b281b4f2c26803cb0dab2c17567a2e841ac2ece585d00b0b1a402c2c6d000961b402c5479680161e472c2c69683961e400e58591200704a08c0078704460e09e8f81063821f000e085910007042c8c000870446001c115261a001c1130116170004587c1c1161f00461c1130007042c89,0xb11175a2c2ebe6ac2eac7cb2eab8ac2eac7c92ebe3ac]
set_option maxHeartbeats 0 in
theorem s11l5_148:s11L5 s11d5_148:=s11g5 (s11h 91 1570 [0xed3a714eb4fba7b4e9d61080bcab9efdfbcfdf989593da75a75a4f449595323effa69257eff668e7a7efc7248ecfdf8c8ca591d9c7f21163ff4c671329bcc4b4af27b377d71fd263fe463f9cc4e71fc4e6b5f08a9315f3918fe37f287ddf1]) (by decide+kernel)
def s11d5_149:=s11s 40 [0x7fcf8007763e002952e801c1ce7c00386b4f8007582c89003bd1644841801c59120270e2c89016871a405a1c6d0038314da007222c890038e5d003ac2a48841801ca9220051471e5a001c4468968112007225a001d4112d001e1c89680077a48b401387245a002173c801c42e79680071644b400087224010b9756162682584d,0x64e8af93f26c7e3832cbb8890471ace621c79c48025bc40871ad0047f9323f003f25d0038]
set_option maxHeartbeats 0 in
theorem s11l5_149:s11L5 s11d5_149:=s11g5 (s11h 67 1603 [0x8c2733672ef9391994939d4ceca4cacbbe5a5ac8bbe2931372b77cd48b0919afe6524c49994f2a657c909352c248c9b96321324d5662c644a62665bdb5848c63d33323d3109fbf1]) (by decide+kernel)
def s11d5_150:=s11s 40 [0xc79d85c65dd80871acb8c7e1c20871af2947f9463f1c3424f0b71c4f0480714418ae8e286b18b0d12b8678c595c62cb13c62c113c62d515c62d015f2847e31615a4f0d318b278e1992d9538e27864a578e358649d596c32410e359d58fc10ee06b380900e418af86895c33c57cae2be589e0857c9e2bea8ae8057caf93e2be4f,0x6538fc85c88c9e11242e4f1c1ea5bd80871a5a6c1]
set_option maxHeartbeats 0 in
theorem s11l5_150:s11L5 s11d5_150:=s11g5 (s11h 19 1619 [0x4cb851098f99098cc26bb4d7c48c613684fdf1]) (by decide+kernel)
def s11d5_151:=s11s 40 [0x6855821db90a3460876e42855821c671a30438cf9870cd9b730edc6d1db8624da0b2ac9f9848471b5f447e08722dc89cc0872244879821c6b0f31c88d7987223c827038d638e589e0871c9f9523f0438e38d60871d11ac2c471c9e21a38e4f043825cd63873cba19a80a5d4051f8798e278e3a5278448e446b2172c4f0442e4f,0x2a3842f258ce2ba58842f1e084f7d31f3e98fc13e893c54c76e3]
set_option maxHeartbeats 0 in
theorem s11l5_151:s11L5 s11d5_151:=s11g5 (s11h 27 1604 [0x76b8cb8ff5761518c65b679196d9e465b0e32d065a0cb21914a32488f523d46590cb02914658271]) (by decide+kernel)
def s11d5_152:=s11s 40 [0x82582f04f45e083085e9c10bc0010437003d79422af28b07a9d7941e805e163508a0178d284c00163506e01781284500bca062600301a83776505e12b1f9bca82f007ca0f4094043708ea82f2808b8f47940437280828f4a020c3e300eb506e195505e600941b9828647a60a121f0e9c7cc0e9cbc1d60141b981e506e0074e5e,0x4e50a8e76cad00a0dca2c1792c67283b1e084e007821b]
set_option maxHeartbeats 0 in
theorem s11l5_152:s11L5 s11d5_152:=s11g5 (s11h 71 1629 [0xa4aa94b5c779e7958a5fa845c091dd2b16bf414402f8ed779826211f495018da528e3a52bb84c0653beb0190ef5ddf86501815fc3e1f5c06a378ba2a8e9f018039cc3e123024700c609195fc719bb84fa3d1ed71c263d]) (by decide+kernel)
def s11d5_153:=s11s 40 [0x3fd41e9410c978128186e505061f1b28187c0a7505e502da5e00a065046003ca0623140cb07c9ca061f002818591800128188c3ca061b802815411400f28148a502ac1ea728147a503051e805250291410e0140a450030a052493005029247940a37005028b228002502914a060a3e0050305260052506e006141d93005076,0x9ca0a1d80056a83700f8a0f401d283d05c80506e1d9505ed8a0bc727283b0051c0f4]
set_option maxHeartbeats 0 in
theorem s11l5_153:s11L5 s11d5_153:=s11g5 (s11h 47 293 [0x337ab8cdc051c0a225f8cdaae38bc4170c3360ee519b06e28e38cd677c66a0cd21c5b70cd016883339dff78cce16a43333a3321df04c433285b13bd7b7c6660cca04acefc6640b521]) (by decide+kernel)
def s11d5_154:=s11s 40 [0x413805a506e000941b8128b06e9c0941b940629380280c537025018a6e9ca111d80058a83700e8a0f801c283e28b0a8ec0142a2c8a145505e08900a0dd894179a4e50766801416450051c8f8003b541f1028b0765031a5e04a051b9422147a40a051ea928146e30a0ac614178c2814764ca051d940ab9780146a83d002cd507a,0x9ca2c1d820e7283b00265507c0035ea0f8a2c16374e5058dd69]
set_option maxHeartbeats 0 in
theorem s11l5_154:s11L5 s11d5_154:=s11g5 (s11h 71 1453 [0xd041a0433606740d0019e030e067f0cfc00fc30d866a0c32e8cd418699eef5c67d0cf819a430c1dc6690cc619ed5c67a02fa05f033c06170cf219d433c003e0cee19dc30b06765700fc2e106750ce800fc339803d008019d002506737bc6727bc671746700f6f8ce2199413f78ce0b7c5dffbedf]) (by decide+kernel)
def s11d5_155:=s11s 40 [0x29790282876f8a0bcd94143b280a12f32aa82f329a82f283692f14ea82f005024a7a19f00a0f40140a39f042c0283e003ca0dc32ea2c1b8a5d458373a505e74a2c1e9c282f385160f82563e12b505e12bb05e516281b8f28b06e19700a0dc004acbca3d503728b1e8ed3941784dc02837041a8a06e008065e9ca281b8f4e506e,0x3ac00437300940dcc0f043774505e40a111d9404]
set_option maxHeartbeats 0 in
theorem s11l5_155:s11L5 s11d5_155:=s11g5 (s11h 64 1664 [0x678d1ae8206b7fde3808c1c7ae38e0fff5c7ae38d161a283fbc6890d1039b4e66424bc9a9cb24fabbea3461df5412345868a04c6890d101a1c342068676b8d0e1a1834284cc969e8d0a1ed700dc02006830d081a0c3d]) (by decide+kernel)
def s11d5_156:=s11s 40 [0x1c9b8c6ec13cc6e713cc6c00a3598d842718d80086e7d5085e657b057657085e345a04f60b664f5b3004f1953c4f0ebb04fb068a576032e4fcaf1f89bb0278418ca95c3ae713cab4013d85a27801fb27b00c52780643de6b0eb00c8d6c195035b03cc8d60120f79b43ac02436b04940dac0f24368048c8f21d60051ad81e146b,0x3e087aec4725e00dfa4f04108e4dc74e10bc7821]
set_option maxHeartbeats 0 in
theorem s11l5_156:s11L5 s11d5_156:=s11g5 (s11h 38 1463 [0x6916e2a34797c971a41eb28d20197c346bd55197438d1ecfcf1a34346868e031406255c7ae0c2062102e6ed54a31033c1723bd56a331816a02061]) (by decide+kernel)
def s11d5_157:=s11s 40 [0x42f3ec8fcd64213c52c216c35421744747dcae5a2109e29e3ea57041171ac4c4213f2042b85a842b88c8427fe08570e908573c11f5cdca927821b9524217865c213dd042db8085d659085e137084f379085eb4109e103149e0820a35d2084f3010ae98215df042f60085e3c1051acf08e93c477d15c53e813c53e715cf045c6b,0x1cd085e7db1f87c8]
set_option maxHeartbeats 0 in
theorem s11l5_157:s11L5 s11d5_157:=s11g5 (s11h 30 1681 [0x1dae85aae8a1319afb9519e78d77b57615ed7e12fb2f64bd05dc13108b813f7d76557977351]) (by decide+kernel)
def s11d5_158:=s11s 40 [0xec1d20021d9e04a06e3cf021b8f6c2178209296c67c216c20a397442c2174f742179f8c7efc23f2c9085e0410624dc2420821b8127293d38c113c48421782c4213fa042e84b842f045458d630610bcb3e3f089084f6810b1ac704217915c7e1c210bcfbe3f36f085e33d085e0ad084ff810b613610bc172109e37e10bcfba3f,0x3c12b1b8008c843700fc1]
set_option maxHeartbeats 0 in
theorem s11l5_158:s11L5 s11d5_158:=s11g5 (s11h 33 753 [0x1a6034b2be7be2af72d71a6434c2b951a5c34b05b7216a2f52b45af572e7f5f3e045ec08a542e7952b5caa55f6bd7]) (by decide+kernel)
def s11d5_159:=s11s 40 [0x3e7043b00084f67a083eb40dc7820fa9b822e1e13d0008ba8228f045c6a3c1171e801e08b9141177a3d041845c7a083171e80098845c8a20d0011722806408b92416a0022e495e08b8f400d045c9808ba81b8f045c6e001171645000411722800418b930004c421b806408760b50010ed18250371e8c10dc0040421b8256a06e,0x9c23a10ec00d6421b800a5843d000d5087c083ef40dc7820fb9b8b44004370a784a06e14f3c10dc29e13d1d85]
set_option maxHeartbeats 0 in
theorem s11l5_159:s11L5 s11d5_159:=s11g5 (s11h 118 260 [0xe08a41940a150c9c19306af0d5c1ab419282e404101aa035386a30d581aa5d1a8835586a60d421aa835486a50d401aa0353ba35306a5140a35206a30d441a843500a051a7834e02df02eee85c205dc114869d0d36af9e16f069a742dd0d3e29142dc57f0c90170ab8d3c1a75ef1a7034d869a57ef6b845ce84141a6434b8a7d1,0x746b176b8d6e1ad835aba35a06b30d641ac5de8a3eaf9e28fab8a3c1ac02c1ba3583a2bb832b045cef432a045c1aac35506a80d580ca418f86a4048]) (by decide+kernel)
def s11d5_160:=s11s 40 [0xf80020c2c8c000820c46041940dc7820c3704143c27a0010550451e0828d47820a3d003c10522820af47a0830828f41060a3d00a410522821c004148a006020a49260010524820aa06e3c1051b800414591400104148a083051f00041829300290437003010ec980043b007e7087a00fca10f823a1281b8f08e843708e84f476,0x83251f0e04187c0a7085e084d25e0fb085e082da5e001065046003c10623020cf47c0830830]
set_option maxHeartbeats 0 in
theorem s11l5_160:s11L5 s11d5_160:=s11g5 (s11h 84 1714 [0x17c02f8ed7afd051ddaf26417c47f1b18362aba20a7eaf7a7ea8d861b0809886c0220a822848e08b95c6c44c9051088a8262ae36006c147f1b0c09586c20d8204948528d7e1af4098bb464131208a35f06bc678d768fe3602b8d7440968cd71afc35f3de35e86bc0d761ae8852d7e8d6e1e8d72ae35c1bb51ad8e6a88d6a1]) (by decide+kernel)
def s11d5_161:=s11s 40 [0x10ac602178c041476084765e4c10ac9821793041476082ae5e0051a10f400b3421e823f4978214a06e3c10a1b8214f4769c10a1d800568437066842f00f810f401d043d049540dc7824a3705c80086e1d9085e381281b8e1e086ed810bc7027a3b1c9c10ec002703d000ff087a6c1281b8f36086e084325e0830b1b8104186e,0x82951e9a04147aa4109d4820a3704384146e3]
set_option maxHeartbeats 0 in
theorem s11l5_161:s11L5 s11d5_161:=s11g5 (s11h 85 254 [0x6dd0dc230541446782621b6c36b3a098ab8db41b5437006df0dba1b7836e81440db81b6c36d012557e824a1b6436c06ba0b4c1b5c36b06d5025616995fa095817d571b515fa36806ce746d3571b4836786cd0d98e8da2afdae0a386d00d9e1b3836686cc77a36585f157cf1b2d5c6ca76b8d921b202f805ef746c9746c80d8e1,0x3014]) (by decide+kernel)
def s11d5_162:=s11s 40 [0xc11150371e0888dc1117a3b4e0888ec002c421b83242178074087c00e021f022aa06e3c1151b8258547608308a8ec0022a2c8a145085e0890010dcd025037343c10dd882179a04f476693821d9a00085914002723e000ed087c401281b8f20086e4012c1d820d0043b0418d2f040a9147a0828b1b8104146a041051e8104146e,0x104f46e0830410dd3810437040c527000818a6e0410314dc10314b]
set_option maxHeartbeats 0 in
theorem s11l5_162:s11L5 s11d5_162:=s11g5 (s11h 97 1752 [0xe8df4ae37c86f60de81bcc3713a37906f857ed705f437b86f60dea1bd037986f27403e007c1bc437806ea0dde2b1704824a1bbc37701250ddaae37086ec007a1bad5c03d76b8dd21ba056af46ea0dce1ba437406e70dca1b99d1b94372012b0dc61b899e412b0262e8dc0104c5d646dc0cf3cc481fc4a553e0bbba94a8dbe1cf,0x6fc0df6bb2524ab5cf292ef5c13176bf46f70dea]) (by decide+kernel)
def s11d5_163:=s11s 40 [0xbc12c50371e0960dc32e0021b827aa06e3c13d1b8258f476083086ae6e137084e083137086e08309c0f413817820c2723e04e45e08312b2f095842f09b80086e0830940dc1067821b820c27a3b4e0940dc7a704374e0960ec1073821d80132843e001af087c0960b1b827a2c6e0830858dd38216375a084e016821b8104b06e,0xe82169d042f3a0960f4e02171c042f380960f880610bc8076]
set_option maxHeartbeats 0 in
theorem s11l5_163:s11L5 s11d5_163:=s11g5 (s11h 106 1789 [0x2d04b39ed704add32528257d29ecc949f9592b3723d122d7af64b4910ad359be92f39efe4c4bcc675f3e3ca30b726665e84ca6253ef4ebf412502f839f41442c8355f6ccd8998d73e14ff95bb9fd3fe7bd2524228902b5fa2b31266a807c232672902a262403e169232665fce7b997f26729a0a9cae0998d5fcb9933d7a2b]) (by decide+kernel)
def s11d5_164:=s11s 40 [0x42708c84ac6e2450958ddf8215bf042f7e0958ec132ccbc1d210ac1d210bc1d212b1d822f197a004ac7a655085e653085e086d25e29d085e0010494f433e0021e80041473e08580087c7eb085e65b085e2cd085e1af085e3c112ccdc88a7821b86ecf0437663c10dd9627821b82259979114217865c213865c2583714b84b06e,0x11274bc6822e3e04ac58dc082563704ad28f8702563e08c8]
set_option maxHeartbeats 0 in
theorem s11l5_164:s11L5 s11d5_164:=s11g5 (s11h 103 1804 [0x82261c8838e010a57cf01103900107008a05e00830113571c7c38d871976b8e3c1c6838c07230e441c80390872002f01c7c38f071701b8afd0370088071d0e381c6c38d00dd0e2cafd037408907190e301c5c38b3a07b3bdae38abb5fb5c03e5700f55c0445701155fb5fb5faaaae7a30a38a33ebd7cfe8e221c3d5c7100e1c1,0x2bf417605ea1ca039387260e4a1c900fbba391871d0216e]) (by decide+kernel)
def s11d5_165:=s11s 40 [0xc10ae4bc29e1251d853db043b0a788e97853c20fb9d820fa963702083ea6e083ea50ec7020fa9d853c7d4bc29e107d4ec23a107d4ec63e10bc61a10bc3ea3ee5e08152b8f411716370208b8d40822e3d0208b8dc1172a3d3408b8f4262109c2621171b883422e37640856c810bd9022e3b04cb52f05a842b05a842f05a845c76,0x92610bc29e10344ec29e19e10ec29e10b1b853c104370427b2f0a784547614f4010e]
set_option maxHeartbeats 0 in
theorem s11l5_165:s11L5 s11d5_165:=s11g5 (s11h 102 1828 [0x6e073f7473e75a351ce5d1cf439e073b0e74ef6b8e72e82ee0bbdd1cd039682ee02ee082c398072b0e701cdc17682e50a7e3fd0bb11f1ccc396020c05d600f839882ea0e6c1cd401e817905d2cf05dc397872a744177571cb8394847340e661cc4399073102f21cc0397872e02ea1afd05d417a072d0e581cac395072902ec1,0xe8e881d0c3a08742350a3a12bf4175368a0be074102eaafd0370dc282881d00]) (by decide+kernel)
def s11d5_166:=s11s 40 [0xf08e840d13b06788e843b08e842c6e0423a10dc23a1151d9008e843b08e8494766c23a10ec6b2109c23a6b210dcb7a23a10dc23a103dcf429610b429610bc29623a10f423a1046cf81aa10b81aa10bc1aa23a10f8107dcb1b81041f73704283ee7638107dcec23a3ee5e11d083ee762d1084e2d1083ee6ecb7083ee6e41b085e,0xd824a3e047d92f660842f04cbf2f65e842f3f3842f3f2842f65d842f65c842f300842f302842]
set_option maxHeartbeats 0 in
theorem s11l5_166:s11L5 s11d5_166:=s11g5 (s11h 116 1854 [0x5b0ea405d83a887500ec2298e9e0375dae3b0075a0eb01d39dae3acba3a687607474c02f21d7c3af075b6cfb5c1760eba1d703ad875a0eb2e8eae1d2c3ac3a3ab81780eac1d543aa07530ea41d443a80f48e905981ba1d403a7874e0e9a598e981d2dde8e94ae3a4874708e8ce94c7480e8a39c2eb5c7470e8c1d1413e8d7ed7,0xed7e81baafdaf5fada2d7ed7e8eac1d983b2ba3aa87620eba1d51d1d9124a8eb8ae3b1a5851d4c3b107]) (by decide+kernel)
def s11d5_167:=s11s 40 [0x43706984286ef810b5f0217be04287a7410a1e8217797b314217824a2c6e041251b8214947c085251d82e421382e424a3716784946e0bf085e08fba5ecc3085e3810344ec7033c21d8e042c6e380821b83fc2178e045476388021d8e04287c381251d9f6c217820a4979b042c6e04d821b8e36087c38d821d9b042876081425e,0x2142c6e0410a1b821454764010a1d82b421382b421]
set_option maxHeartbeats 0 in
theorem s11l5_167:s11L5 s11d5_167:=s11g5 (s11h 78 1895 [0x14da7f67a2d32016bac8c504ac35d26d3ed759bcc04554c8cad7daebb982885828eef45a75ae2022062633998d7159f4d7cf5675fb5c0dc740450808a119f1909b44ab6854125008a5f6bf4bc505e05320157d1]) (by decide+kernel)
def s11d5_168:=s11s 40 [0x8951d848c217822cf97b33c2179a0422337044842734089086e6810b1a9a042c6e680821b9a04447a681151d83b4217915c2178209c9790042c6e048021b9a20087a688021d90044476401151e8204297823ef97b334217952c2178df42178a34217826659782223978dec217820de978266497b31c21782140d13b067842876,0xcd1085e08a8b1a822a2c6e041151b8222547a08]
set_option maxHeartbeats 0 in
theorem s11l5_168:s11L5 s11d5_168:=s11g5 (s11h 61 1921 [0xd99f95332a403d2cc03e2cc03e007c159934ad304940baabf6b807a00f55ca956f56a4849000f49300f8201e8e6b00f401e97d05e542403e2fa502f6bf412b57e82ecaf5fb5ebf6bafa3d]) (by decide+kernel)
def s11d5_169:=s11s 40 [0xf041252d041252f0cf842d0cf842f041472e041472f085842e085842f047e32f3f0842f2a6842f1bf842f132842f04cd32f02083366e1530410dc0826e37660410dc0822729b938c104370419b2f0a9842f04dc5e089ca5e4e3085e0888b1b8104446e0b1084e0b10888dc21a1111bba042e74085ee81111f1c04447c085ea5e,0x1b1842f199842f143842f04cd72f66a842]
set_option maxHeartbeats 0 in
theorem s11l5_169:s11L5 s11d5_169:=s11g5 (s11h 92 381 [0xa879b76b8f34e8f021dbc3b3074427eb5d3f5afd5016bd750147650e86ae9ca8edc4e5476e57ea70b5ebf6ba80a2e787990f30993d9939e2e7024a0f2e1e58d3eb4f3c24957aea02d71e543ca2b8f261e495faa028f221c083c407890f201bf59fd1e3c3c6aba80a3c7078c0f221e403c587870f1e1e383c38663c6878c0dc61,0x1dafdae38]) (by decide+kernel)
def s11d5_170:=s11s 40 [0x3030ea78c13cc7a2b841982b8030a8e601d16cf181467006010a41803030524405230670870060ce9805033a60078ce98514ae9801631a60058ce9800233a601c0e69800c3aa6b0574d38ae980163580e05b4c0101cd31e14674c0010a41a600305245300a4670874c00ce7855c9e79f13c03e2c6b0009f1ac03e1879329085e,0x3c60ce60634ae00c1633803008ce01d183980]
set_option maxHeartbeats 0 in
theorem s11l5_170:s11L5 s11d5_170:=s11g5 (s11h 71 1682 [0x1af8b2463702df3654636f90c8dbc5b2ddbc7a07bc6dd028836546dc0c6db2293655a36d2df1af4efc6339946bc0f3e1aecba479d0c79f0c6d91b4a33a946d80c79f0d746bbf1e796f36946d70f3a3a9479c1cea31b586d28c79c346d53bfb7f79c51afd]) (by decide+kernel)
def s11d5_171:=s11s 40 [0xa600630874c00d69801839807d40d600f3e3580a4f8d610e01f1ac0187c734c01f1cfb0a2f0738a2f001af1479042ac1ae702146b016851acf22146b0016228d601c0a3c84480146b01c851e4f20146b003055044803c30522400c1459120010c14893c3051ae95827cea44f0018a4f014860a448438018291200c50339e3047,0x9b80146b001ce28f4006b451e8f4e146b0015a28d600f1814834c00f0a41843]
set_option maxHeartbeats 0 in
theorem s11l5_171:s11L5 s11d5_171:=s11g5 (s11h 41 759 [0xd881b0d6f1b083ce85ac0c79d0f3868d82199c34887a30f421e795a28f4016e83d186c00f3a57e3d107a20dc21e7defc5a53b8f42ec6633b8f38f7e35fadfb7893a1]) (by decide+kernel)
def s11d5_172:=s11s 40 [0x813cf10c93ca10c95c005096359ec44f0188b1ac00ff8c3e00ec30f80039c61f000d68c3e5a184d016861b4606293400c0c536b40030b227b0c2f0738c2f5a184f1818a4f00e861e400ce0793c14e4f0a7f45700e0ba1f738ae039174f60278858014793df005b007f628f40096c51e8f0ab06b1970028d6007fc51e8076147a,0x79b143390c962782219279c2192be6c8fc866]
set_option maxHeartbeats 0 in
theorem s11l5_172:s11L5 s11d5_172:=s11g5 (s11h 21 1956 [0x18120230465ea807e1099bea9daabf38153c51ab8a20be0a6131]) (by decide+kernel)
def s11d5_173:=s11s 40 [0xce72d13f602279c9c08ce703149e0385035803dc0d60387a39809dc0e600d6f81acb9c070358071c0f200cb4b73b815c0702c6b000b81ac20e715c007fd035803c1fe6b0080a5b0ff4052d804492d800ff2c6b00083fcd67002a2c8301c151cce0a295c020e0733831a573803e1e4e05c80339c1d92bda6c4f001965d0019657,0x1ed84f39ea819ec7a2b9ccdb2b9c3792b9c3d38]
set_option maxHeartbeats 0 in
theorem s11l5_173:s11L5 s11d5_173:=s11g5 (s11h 31 1896 [0x3d507ad0f581ea43d580370f5a29147ad202a3d6063d5863d607ab7191ea80248a552995a3d49631188f4e1e98b]) (by decide+kernel)
def s11d5_174:=s11s 40 [0x7463a6b00e869cd601d723c801812d9e744f75e8ae01d1635807408d601d2a39807480e601d0569ac34c03a35b668fed4a278027d27802a72780f928f201c049e007cc96007cc9e17200a19c7673849e3b39be4f1d92c4f1d9044f1d92857cdd1f8ecd0279e1d92785c8ec93cb3c7649e70da4ae7000929cce001473a9eb04f,0x34c07c35807540d600f3a358075e8e60273a398]
set_option maxHeartbeats 0 in
theorem s11l5_174:s11L5 s11d5_174:=s11g5 (s11h 45 1307 [0xeee1b3836686cc0c7130e24b78e061bfc37887760f601dd5ce47ae747740f5c18bb61dcc3b906cb4bf2e365066d0f5e1f63b893c63b8063d706028076f3476e37df1]) (by decide+kernel)
def s11d5_175:=s11s 40 [0x4f2d807ed2d943692b802824a73005051cea01c0c9e7522f3a9284f3a9004f70f285729ea819cf4e286729e8b19ed1427801a127940c527800b7278028a8b20c514a15cf2028672831a5700b5e4f006064f70d284f0d329e8ce03e5035803df0d603e23c9ac07c32135802e32dfc2e32d802132d80f858d60017c35800adf86b,0x10631a574431a573c10a4fce31f805b72d805]
set_option maxHeartbeats 0 in
theorem s11l5_175:s11L5 s11d5_175:=s11g5 (s11h 53 1912 [0x3dd87ba5bfa32b55a256afbe3db07a80f501ee45728f6a1ee43dc13fdf1ee0d8f6e691459f4f58f6e1ed96f2b150e5ec53c7b00f6a2b147b215aa23da07b10f6611ec88628f6268a46ab]) (by decide+kernel)
def s11d5_176:=s11s 40 [0x391644cee457001db40da00f0769b400769634800ed2c6d00083b4da00eacba1da7565d001da4466d089001da6d68003b4b22400e096359e4160ce83815cb946e80b94ae83915c20d05033802e52b841a02c67b4809e803149e003d4b6003d4ae010723a8040e0ea31a589e086349ed0634af9ca3f18da04f3c31a4f18db057,0x4ee47501c8b1b4002e46d01c888cda1120391b4072547568]
set_option maxHeartbeats 0 in
theorem s11l5_176:s11L5 s11d5_176:=s11g5 (s11h 37 1978 [0x54d526b188cd6301283194cdd553d44623136d73f184ede5319acdb55b696f213199b0a36f1]) (by decide+kernel)
def s11d5_177:=s11s 40 [0x5278a2d82b8418a295c00a296358a2aa2c6b0030658d67fe2f007fe4f687fe4f5b9004f00b5a4fc44824f089c44f69ea819da044ce3393c8dda13c95da1e9c67004f2576803d1641b40138b20da0798035b40168d61e6009ed2d13f10227b49c08ce00e949ed03149ed00743cb400a8b20da0a295c072a06d007b91b4072f475,0x1452c4f145044f1454457ce71f8a2d0279e14]
set_option maxHeartbeats 0 in
theorem s11l5_177:s11L5 s11d5_177:=s11g5 (s11h 49 1988 [0xf9c18f9c198d4e51f346c2a9ea232e3e60d8557d7e536547cc0f961f203e587ca0f941f24bfa9b4aa7a9b8a3e48dd57527a4a67e4de57723e38e67e47c8300af247c60dec8cdf488080]) (by decide+kernel)
def s11d5_178:=s11s 40 [0x46701d281b401ee86d01d0b1b4002e86d008025de88025d3dd09e002c7a1b443407436807140da00f38368071e8ea027383a807058da00138369e704f71e8ae002c5c1b443403836e748fdd2a2bb8545727954573d61519c20d5503380b0a8b20c20c02a2c83016951aed2a2782b0a8ce18aa89e03a2a3c8044a8b20c0385475,0x45e8b19ed2227a20c527805b127adfa227886a2f]
set_option maxHeartbeats 0 in
theorem s11l5_178:s11L5 s11d5_178:=s11g5 (s11h 57 1998 [0xe4c46a33398d2670aabca535989c2a712c7911c795756448c893855a49c4a71a9c8af3351461b5135d594c7918f213998c55a539ccc7a67128c4e25398bce2484c4de51]) (by decide+kernel)
def s11d5_179:=s11s 40 [0xc49e0010ff9b8002ec6e0563d19c02dd93c0020e737000435a6e379044f0839c08cf9de089e2a738119f3b43149f9d618a4f7ef0c527862d827862fa2784186293e706293c66c3149e2a618a4f04fde4f0015608ce34600119f306293c4843149e002acae34600ae01c149e8ee2f477444f477004f2e5445745ea819cf4e4467,0x1d02279588bcac4113c1382782ec4e05d89e00a]
set_option maxHeartbeats 0 in
theorem s11l5_179:s11L5 s11d5_179:=s11g5 (s11h 56 2010 [0x8ce86a187a2757d301af22a3c82861c0997389563577aef65275c466533914ba4ebbbd75b2910104379bb8959177771c191bfab0a4716471a4e05e84ce15199c91]) (by decide+kernel)
def s11d5_180:=s11s 40 [0x19c76c6e1063b6579c3b6570839dc0e61073b91d420e70739d820e70d69d84de713c76c7f3839cbd386b4bc1073a819c20cf4e33801db2b9e9d60ce6f2789f9ea3f01d8b1b801fe93ec7a2c670e72c4e2a917800e72c6e2a9004f0839c58cf6b3cc9f6b3c49ee27689f69c449f691bc9efe3689f6ac13ed7a27841da27da9c4f,0x3d392ccce88a7a719d116715c20e71ab99c20c4de7]
set_option maxHeartbeats 0 in
theorem s11l5_180:s11L5 s11d5_180:=s11g5 (s11h 67 1610 [0x7f20fe21fc03f387de0fe41fc43f787ee0fe01fb43f607ef0fdc1fb43f607eb0fd21fa83d687eb0fd41c1034087e90e3283a3f187e80fa4193c380867e747e70fd01ef03d1f89d1f983e8847000fce1f983f207ac0fcae8fc81e9802113dac511f59d1f8c3d607c70fc4e8f4c1]) (by decide+kernel)
def s11d5_181:=s11s 40 [0xbc107ea819c0703573589b80e06b083e140d60391ab9b44dc07236841f2a06d01cb81e439e81380073d037003c1ce6e0e71d72f000e72853d000e73573709b800e737041873d037073d82f000e7e07a001cfc8f81cf409e00f0d69b84dc00d69b820c6b681b86b6c17800d6f03d001ade47c379cf727ce3fb2f4e25b2f1e9c4f,0x3b7a2f58f540ce7ac7a33b2cd0279058bc20c82c9e416009e01c1c9e26f609e107d8]
set_option maxHeartbeats 0 in
theorem s11l5_181:s11L5 s11d5_181:=s11g5 (s11h 56 2028 [0x531fd873352ba74450d3c3fb07f50fe81fcc3fb12673aad2a742fbe3fb87f7759151fd83f80e2500dc3fa80407404357010c0c23a1a1ba0218043571c7f40086e8f5fb5c0370080010c3f9876454037080801]) (by decide+kernel)
def s11d5_182:=s11s 40 [0x8358cb80746b29700e8d679c58368cb80706d29700e0da01d383c803c3fe6e3c3ff60dc32e007fcdc01d0ff9e80381ff3e761e12f00ed40dc7bb138f762f003dd8dc76fd8bc00457b1e8f76279eed60dc32e03b1b8a5c076370075d8f401c763e0cbd8f467297b1e8ceeac7a39b8b1e8ea3ff63d1dbb58f4761dbb0571dbf457,0x1d873cbc2dfd8bccb760ae7f760bc4b760bc416789e417609e79d5]
set_option maxHeartbeats 0 in
theorem s11l5_182:s11L5 s11d5_182:=s11g5 (s11h 68 2040 [0x104840e0011c0e3d372334984d6679a9e8a13699eaa7b289ecb5c6e75ae0a2017c5cebdedceb7a5f45d614677a6b883120701e42f4406a068cd594350084c67722d7b917a233051023305f0533984c669359cd6b]) (by decide+kernel)
def s11d5_183:=s11s 40 [0xb8dce5cc15ce5c7e09f1449b970c7cf970cbccbe608ecbe609e8f608519d1ec60a3aa038214674071828ea80e60ae033fcbc00eb4b60141cb79fa3f29d33f2da258f8a7512cbc8963f29dcfb2f0044b2f00cf92d803bd2d8060b2d8858033f3c885804b53c8033f2d804b52d8065d25b3d003cdfe6b7434e4fec3325e115ec5e,0x9fe289eb0a24ba9fa28ba60114499cc0c2893a9c]
set_option maxHeartbeats 0 in
theorem s11l5_183:s11L5 s11d5_183:=s11g5 (s11h 54 776 [0x4ad1020e9018ed390142024407880e536a408080d538a40786407080d344ac7be9d5203040586405ba4053a4049bafd1c543cdac55af62ad71ebd8ab5fad0d28afc6931010201c18807e108721]) (by decide+kernel)
def s11d5_184:=s11s 40 [0xed3e27be585d7cb0b749f0c35d24b727843be186b0874bb27b30be2baa8be2b8ddbe2d987c58ce6013e33987c30e661f1cc9d86a4c3e3b184bb2b8d4be2f5230f8ce10e61f19d2e5f13c325f16f4047e99f1633a604f8ce99f0c3aa67c30e699f1f09d933e7f53b264b72bbe3e12f26a4f8ce10e99f19dfcdf13f13e2df47c5d,0x2297c5b7c5225d0eb7c4f6009f1adf06293]
set_option maxHeartbeats 0 in
theorem s11l5_184:s11L5 s11d5_184:=s11g5 (s11h 10 2065 [0x5fd7a1aa8614a035306a416bbf]) (by decide+kernel)
def s11d5_185:=s11s 40 [0x72e885be2ee868ff42c7e0b4249efe2089e09f0c49b848413e37090be2f027c88d6162f89ee1f175f0c1978225f13dadc7e0903e35870be2f3e1bd2d856be2784dbe2f05cbe2785fbe2de838fdf0e6979f05096f414616ce8c616df11b8c3d607c30f4f861635827c30d781f178dcd2ecaefeef89ef8424b66ea96e577da064f,0x10e16a470870b52785a982bbe14]
set_option maxHeartbeats 0 in
theorem s11l5_185:s11L5 s11d5_185:=s11g5 (s11h 14 2066 [0x340df01be09886b20d601319094262131]) (by decide+kernel)
def s11d5_186:=s11s 40 [0x2241146bc40851af10c1479c5489e9b115c174146da46964f4c69657185585d185585b3008614ce6061461d46a4c0c29d86a4614bcff260af48c0c299ed2e278a08a27ac5c5d117145d3009719f43cc15d3025c674c3171d531cb95c10c2ae3709898238989827e40428cf9060a3ae4a447c9489e9b215c2d410a3385a8c1475,0x1a222f4c0855cce8fa374c8fa5747d1fe]
set_option maxHeartbeats 0 in
theorem s11l5_186:s11L5 s11d5_186:=s11g5 (s11h 42 2070 [0xcc463da7b4c94a38921ae029403c6b7ed6a7359860cdb142633e8430ed3a4da61080a603436d510db5b6aecc76631fef4d6b]) (by decide+kernel)
def s11d5_187:=s11s 40 [0xa67028ea98634ae11298519d37214754c0900a41a60ad14674c316574cb0ba99616c21d32233843a654670876898ce10e99019c21d314338439c4c670874c30d610e7c24f4c60b19d318046731c0ae99d15d31818754c6061ccc1f095d30d495d35230670874c60ce5ba2f2dd044f046964fb42ae4f2dd144f582ae5d401145d,0x85a614754c18a4f4d689e0b80a35a60488520d30588a33]
set_option maxHeartbeats 0 in
theorem s11l5_187:s11L5 s11d5_187:=s11g5 (s11h 39 1490 [0x7ac1050208c62481f0f5820984140827104c20944120821104620803208841088200da40f881f5bc636a40b39ace8a6647a60fb02079ded3a491]) (by decide+kernel)
def s11d5_188:=s11s 40 [0x68119d35a14674d68ae9817014834c6b628ce26e98519d30738a3b261ad14764c3051642a60430521532c2aa65830ea9960a3aa658534cb061cd30218290699615dfdd30a33a610914734da2628ce9971451cd35218674d4860a42843a6e0670870834c670874c30c610e98619c21d31f099c21cdd5319c21d30c14854cff657,0x9861635a64030e698a0c3aaa98fd305395d30b695d30d78a3aa60c523a6b4474d]
set_option maxHeartbeats 0 in
theorem s11l5_188:s11L5 s11d5_188:=s11g5 (s11h 76 2089 [0x18cc61321232594a6b32596805e0143620e7a525968051ecca48dbee7d3b7bcc92577fef24d4a6b19adb41ab4a6b3a0168356d06b41a884c6340ab6f15b794c12a7bddfbbff79b918bcea62efda4728c8e51ddea378a91aa2d]) (by decide+kernel)
def s11d5_189:=s11s 40 [0xf688ec9ee3e289eb08ecba75628ba60111d99d1f4c15d2e4c11d2e4c13c3252bc51ac32410a358648c14793019257041da28da10ecc64f30cc6574dc0b19cb9d37033a61858c69861633a60430ce9867039a612318754caa6574d80ae9911633886a64467d1544574ce0ae9901633a6d8574c50b19c34d31433a6f8574c14257,0x149d13e91828673948c19c6a6913d544c15dff45]
set_option maxHeartbeats 0 in
theorem s11l5_189:s11L5 s11d5_189:=s11g5 (s11h 23 2100 [0x36de31cfabd2427ded3d1ca6246dfce4955192ab9f8c463]) (by decide+kernel)
def s11d5_190:=s11s 40 [0x3160cf49d1833d23030cf48c1b999e918399338d4d23067a462004cf48c0c14850873030ce10e6060a42e8b982b8dd982b987ff2b8859814753df30573018a4fb4609e6012214833016228ce61c0a3a84498146731c851d4c0240290628a60ae602b4519cc0af95cc2c2e98585b143325ba461119e91854676948c19e9184067,0x6160c39980430520cc2c2baaa9814673028664e663464519cc3908a39d2]
set_option maxHeartbeats 0 in
theorem s11l5_190:s11L5 s11d5_190:=s11g5 (s11h 35 2102 [0x2631b7e04a0952de53b78e66b1dbede3d1145bafaaedf6f099b9b789cd6131cfede31]) (by decide+kernel)
def s11d5_191:=s11s 40 [0x860119cc722b981c12b980528ce172608e602fcae606fcae70c0233980ff2b981cd2b9818a8e670c0c3a982692b87d982ba418fc6a55549e352089e706a4ae606bc51d4c06291ed1823da3008cf68c0a33da30573008558418cb981467303fe28ec63b0a3b0d39814673030516429804305214c2c2a985830ea6160a3a985853,0x180cd2b981832b8449823b4089306769a36576]
set_option maxHeartbeats 0 in
theorem s11l5_191:s11L5 s11d5_191:=s11g5 (s11h 43 1447 [0x5bcf258f96de424076fb7903e211c423ade42313556dbc8440c8430b683cd640516e02da2de41d0845103eb7907e211441f079e10722108422084310822108420883c10761]) (by decide+kernel)
def s11d5_192:=s11s 40 [0x3ac27981af2b982c92bc01980467300b719f31804673008624ce24260119f3182b890982b8d39823ba1a730677460119cc0c095cc0de95cc19e95cc02085339dc9823982312b981858ce6010c33ba3030e66060429d520cc15cc602b98047326747f305755530471a955530671a93008ce60664ae2a660119e00c113cc025467,0x438af93c21c62c9e10eb09a10eb051b421d612c21d60c3584]
set_option maxHeartbeats 0 in
theorem s11l5_192:s11L5 s11d5_192:=s11g5 (s11h 40 1206 [0x7dfbfec83b1052cffdf8b42f7e2f2abcaa36fb78a88b9fdbc84b0edf6fe2d4458110946ede425057c37de29fade424ade36f]) (by decide+kernel)
def s11d5_193:=s11s 40 [0x10c1529127010c1489388060a48820a7146b042da28d60b00a35ac1858d60960c35825828d700a2f805444fa4e09fb2913e9202867d1f284fa414e4fa5809f49c0a36d218d27d2e428da28b489f4857c9f4862c9f49613692c146da4b0974960c35d2584fd1d144f0877028da10e31a4f71b144f087e428da10e28a4f719144f,0x661828f21623051ac33460a3c8448c146bd83051e4]
set_option maxHeartbeats 0 in
theorem s11l5_193:s11L5 s11d5_193:=s11g5 (s11h 33 2080 [0x7bf92964b593164d52131342c9cb27acd0a37316515f9fbf2100416a5256cd0a41b1ad20f0416138e8159a153d6d1]) (by decide+kernel)
def s11d5_194:=s11s 40 [0xa46eb0bb81617560a2c6d04b051b4f7c616c2b460a35a048c14733af1828e6b6e30b631014b66463051ad20460a359718c2da848c146b1191828d7f860a398748c1473185a65b18b065b184e25b451585b5889e5b0a7585b584d25b0fb585b582da5b237585b5958b781616d622696c10cdc29139810c1489b40861aed0c146b,0xd211f8c0c5146db43051b5a0218291214eb0ba1f6b0b]
set_option maxHeartbeats 0 in
theorem s11l5_194:s11L5 s11d5_194:=s11g5 (s11h 57 1488 [0x108820c831c0843106218e46e47a50c864fda721084183df8c70210441786390c1a215842a9ad215c42a08533485210a22140427b3f690ac2155efc642a08530c5d610a4190a2190a0213df42909c21342ed05d9109ae905c1]) (by decide+kernel)
def s11d5_195:=s11s 40 [0x480d76900a35844a0146b0f5145b0f5145741c851d412044290681c0a3aec0428d61c20851ac514120358a282146bd251f9ef942b8d08a2785b8a27824050520cc0c513c574a0a359b68a2d8568af93c34c57c9e54e289fa462f0bf557146b6510bf2d820bf146b387be57041fe28d67012014830cb145d64f0a12d820a1146b,0x72144466d089e428dbc852a3a8448768a36844ba27824033629062a60900a41da0]
set_option maxHeartbeats 0 in
theorem s11l5_195:s11L5 s11d5_195:=s11g5 (s11h 34 1959 [0x42e07bb10b6e90461f343e2085a10b41f3840a08370f9a690681fbeaa2970104aaae00aaaa90982121d690b2190b0211c3d495251]) (by decide+kernel)
def s11d5_196:=s11s 40 [0x8de4fb42424f0f30428d61e68851aed02446bb48851adc74513dc95113c174442912163d051b5c0548a3cb81458da09c0a34827028f209c0a36b81f92e8fc8a2e827028d609c2214890b17028da21ae051b4104b8a35e938fdc0a54753151798a8a2798ab4278798a279d28a27844a2146be428b1b4172146d295e45d295145d,0x34a47e15608519c68c10a33da19b278a9da27dadc4f04]
set_option maxHeartbeats 0 in
theorem s11l5_196:s11L5 s11d5_196:=s11g5 (s11h 55 2104 [0x6be431884e10c4e909a218c4313bdfaf7bbf2807600ec4308860129a1148e5272321759fd00b96449c90c2218042f885e046449242d31c90be21785265a521693facfea42e82307f9df943780949217042db94f191]) (by decide+kernel)
def s11d5_197:=s11s 40 [0xd391f844e027b4c058d780704bd80214ba67b80bc15b809eeb016c2e7013f00df97b4dc7e1f380bccceab657d35c04fc025e5d6655592be0d3327e03472d902e02e82c01466b0ebc04f409c0573afc057cd80ba14eab6572d7c05ed311f991e02787daac95f030b979207013fe602decc05dd2f1fc038fb040397b4b47fa563f,0x3004b97b02a2c6b]
set_option maxHeartbeats 0 in
theorem s11l5_197:s11L5 s11d5_197:=s11g5 (s11h 7 1422 [0x4320864080984fda7]) (by decide+kernel)
def s11d5_198:=s11s 40 [0x429cae89230b614e19a575c91787d942c670d30fb2867d432857183e64b0fb183e66b5c9184f19a824f3232830ce70c8c619cc8c29c9e092149eaba370fb55d2baae8fc84c616c3ef615f4fc613cb5c8dcbc14ea124f8090a72b88c85393c3eff15c3a429caf80494b633f80b7a7a3fd3b1f82c1b8db9816036e0dc5d0b1c04f,0x45ae4f2d7d45279c2d72b8c1cf2e9d785395d57]
set_option maxHeartbeats 0 in
theorem s11l5_198:s11L5 s11d5_198:=s11g5 (s11h 14 2149 [0x1de01c8236270989bc634e34fda7]) (by decide+kernel)
def s11d5_199:=s11s 40 [0x2186b743151cdd2018737415a30d61a6e861af5247e309f49e54e309e17250619c2e48649e59e4324f3830494e6714acae6b63381acb9c670359968c2d94a8c2d94af02d8ce058d608670359c18a8b20c67054733824630ea80670399c1810a753817230ce19630ba19630af8861635aa78c2d8a9820a7339c0414e6739a8e57,0x5060429d5d0c31d35ba1a7186b181185b743f25b1f9185b7430b1add0]
set_option maxHeartbeats 0 in
theorem s11l5_199:s11L5 s11d5_199:=s11g5 (s11h 9 2124 [0x219843326d5118da0ffe3]) (by decide+kernel)
def s11d5_200:=s11s 40 [0xc3066cdb9866e368cdc3126d05a9e4fcc24230db0163f0ab19b8ea3463371d42ac615c68c615cbc461742c485c9e21a42e4f6511232e8c18c2c6b681e630d61e6309e30e949e38230b1ac71c88c9e11238e4f6838e58d638e30b1ac607a96d93c214bba9a3fd4b1f941824a7352b28571a1184f0b7184f283151641891941875,0x35447e0a02c9e2a63371b42ac10cdc851a3043372142ac10c338d1821867c]
set_option maxHeartbeats 0 in
theorem s11l5_200:s11L5 s11d5_200:=s11g5 (s11h 12 2151 [0x133521319a911c1cb072c3ca131]) (by decide+kernel)
def s11d5_201:=s11s 40 [0xae593d9a45e1f2cd24f7270f92787ca8593c844b13c110893f5548449faa64224f21155f279b390893cc1c844b62eeabe4f177367278bb95796ce07c96339c0f955f339c2af2bb666927b650b2787c86595c107c943387c9b39433957942b85090896c3e4964bd88d9c9f88844b788abcb61f22725e1875a5b3bd185b1867e5b,0x620c92d92ca5e9784e52f4bd8a034b6cd61425bc4cd65b5cb1787c]
set_option maxHeartbeats 0 in
theorem s11l5_201:s11L5 s11d5_201:=s11g5 (s11h 19 2153 [0x33984c66205840c2c269c462308dc6f198a71]) (by decide+kernel)
def s11d5_202:=s11s 40 [0x6c964b13c112c93ce12c95c964284b1ac32c284ae08a05099c964a15f16ac9209af116e92f116e93f10de96c6ef116d9b47f8b816f107f96d2e7113c4e4b13c109c93c4e52849e4822724fc427258d627301e5ed57c44f793c44f1774a1278bb92093c5df11635e21d52e8bba7897b106595c2e7113c32c6f882fcb61921425b,0x3808284ce7028781cce07f8509cce2a995ce2b095c28781]
set_option maxHeartbeats 0 in
theorem s11l5_202:s11L5 s11d5_202:=s11g5 (s11h 17 2159 [0x9b842653101820384a631c3fc0d63102823]) (by decide+kernel)
def s11d5_203:=s11s 40 [0xb719f33619b33e667327ab2ee27b63812bead8fd58c32cba196cda5d66f0cb2e865ab097432cb11c106591d9c432c8f022196475630cb2b865b3695d9bc32cae196ac2570cb8152bc0986595ce0659633865f02b87f86595e044e06599ce2b195c1360cb33b38b60cb33b378fc2dc5e16ed88e16e09b19ce05096319c0a12c67,0x1d07f96ce13e91ce0f991ce05f96339c0bf42733826c7026704d9cc4ce2a6d]
set_option maxHeartbeats 0 in
theorem s11l5_203:s11L5 s11d5_203:=s11g5 (s11h 16 312 [0xcde6f21e443c087710ec21d443a0de43984bf081a21a831]) (by decide+kernel)
def s11d5_204:=s11s 40 [0x3c096553c09e0b858359add827f6e05e04e381acd6dc13cb9ca149e65a589e5ce65a4fd8083fcd6893ac24f4492c4fe0a8b19cb9f82a33972f02ba0e058ce09070318241c0ce6b683819cb9d070339c29b2c670ff29b2beaf9c29b33824053667d5d40536673808214ce708c4afb0a6cae7038559cce70384b19fe702dbae05b,0xb90c928671bf2858ce1a637e50cf02650ae13637e50ec7189cae7128cae55]
set_option maxHeartbeats 0 in
theorem s11l5_204:s11L5 s11d5_204:=s11g5 (s11h 19 2170 [0xda9349986a6a2884c63359bcb61297ea13597ca2d]) (by decide+kernel)
def s11d5_205:=s11s 40 [0xbf2884e670bf55728670bf0ad28670d30bf28670bff850e6e82fca1cd58ca15d20ca15dd05f96d55c2149e8a7ac64f4532c4f45328574534272785f93e93c2fc32cae17e3e64b0b90bf28672cf0bf28670c97fd27864fc2dba0c92da578ab93d2bfa13cbd4b13cbd50949e6d684a4f0c90cb2b86493e93c3247cc961923e64f,0x5cba28670b909b2867283e64f0b9744f0b90cb2385c865943396786591c2fca1633820bf2867]
set_option maxHeartbeats 0 in
theorem s11l5_205:s11L5 s11d5_205:=s11g5 (s11h 17 2176 [0x35e7e311ac26335dbfa31dbfa3]) (by decide+kernel)
def s11d5_206:=s11s 40 [0xa15c26c60ca1d82b46649e2ba1364f0d319927fc1992d90984d979d0cc96dd1b696c26c604bdace4fa4f284fa470b794470b72928ce2ba52519c34dd4a33820cb28676710cb286728ac2572902a570ad0cb2386986591fe06595dd06595c26c32caef5e3e64fd651f327a21f32785cb82785cec27941f323b97942385cfc2867,0xcc96278219927b8b8cc93f5ac6649e94a3325b11536d2d85b84d93f5a4]
set_option maxHeartbeats 0 in
theorem s11l5_206:s11L5 s11d5_206:=s11g5 (s11h 27 2182 [0x830106441284c7c551059e329bcdeb33784de63339cce26231188d2623]) (by decide+kernel)
def s11d5_207:=s11s 40 [0xa04a8cee869d019dd024067744f25737d74577437a5b1bb745b137744f741ce5e7435a5e1812c4f043024f18131d278d38c093c6058dcbdadae89e9e6e89e22a63a4f1151a727ba12f2e88ab10979d056aa338568c093dd05b93dd0ae92dd0ae93c34dd2a338698c093dd19093c84cad4bc8fff0b656a3025e7502e5b47f745b,0xd3213279bfba2bba2b127ba5463a677434ea8cee951633b]
set_option maxHeartbeats 0 in
theorem s11l5_207:s11L5 s11d5_207:=s11g5 (s11h 30 2187 [0x25f297ca1331946df6f010c76a8fef103c208827efb780801fc8501001b50426d8c6620b026b]) (by decide+kernel)
def s11d5_208:=s11s 40 [0xa19d2fca15c60ca16338222f286729aee5722f5458ce19a45e570b740470b70480ce08a04299c8c4a15c384b0ca19c38411433c0c942beba8fc2b448ca19c574a6b999c2dc5749e2ba51519c34c60ca19c34c8bc8e1a645ea8ce426589e0884c9e427ae24f213d6f27909a3c93c84cc849e16ff09ff08bcae42615a4f15df84b,0x5b9c093c2ddb0c9ed9e16e4f0b7dc4fcc16e4f1a154470b754470b728a8ce0848c]
set_option maxHeartbeats 0 in
theorem s11l5_208:s11L5 s11d5_208:=s11g5 (s11h 33 2191 [0x6f1079e729bd849c0be7a883a098cc5613f35441c0cc6d75122036f15984c7ca5106c3884c7771]) (by decide+kernel)
def s11d5_209:=s11s 40 [0xeec0cd2eec3b927918a60978525304bdb206cbacea10a5dd8cea5d0e10f12793196278226327931ab393cb0c98c9e5866164f26330b2e8f1ab393c78cb0c9e08adc9e58656e4f1e32b72e87093a96c3843d4ae58610a4f2630852e87091897b616193f6131977615b974384524bc6fae0ae77a50ae94650aea5e50ae16e15647,0x78d364bdb35ec9fb35e4b68130cafb03d4afb10723aec1232]
set_option maxHeartbeats 0 in
theorem s11l5_209:s11L5 s11d5_209:=s11g5 (s11h 18 1055 [0x113c227444e089d0c89a090e22703226c44d089a348991bc89809941]) (by decide+kernel)
def s11d5_210:=s11s 40 [0xc19c3d46fafe2f0433610a671530410a670410bb8db9810429b571c2149e2a610a57cc10a5d08908527f20852eebe84293c8c4b13c111893cee48c49ebd24624f5c7404f0f50852ba0e410a7548340570cd0852eec05b8db9b60236ecdc5dcdb0ba113b09e9863fd9c8bbb03b4ba292589e085249e29303a5e57fd84fd836a5b,0x11283919f907a95c3b43d4ae98a3f0f340470481]
set_option maxHeartbeats 0 in
theorem s11l5_210:s11L5 s11d5_210:=s11g5 (s11h 18 446 [0x212885a0c89f1140b79140227c425adfeff7d1090134089e03961]) (by decide+kernel)
def s11d5_211:=s11s 40 [0xae391755a4b13d5a76149e1e61da4f701da5d0480e04ce2a683719e094113f32019b338282327a03812bc128fe08c7f0421ea5b0f54c32da6287a96c3d607cb6d03cd019c3d4b11c107a91e0843d4ae1ea986574c50f52b87ac0f95c3d760cafb021ea570f52232384487a91da07a9633a04c52ba0e458ce0907233a0e444667,0x112e09e1e6a88fdb9178eecb13f92a2c670f3e44fe9c8b]
set_option maxHeartbeats 0 in
theorem s11l5_211:s11L5 s11d5_211:=s11g5 (s11h 9 2209 [0x37d46de3329f6de131]) (by decide+kernel)
def s11d5_212:=s11s 40 [0xe1621ea4710d0f523f40f52bb80f52b84b87a95d30d515dc0919752fcb13d2ff6349ee048d51d554d515c48c3d4ae8d22f0cd46927866ec593c337a175c0669745743349e19a6064f2ef2c4f2ef42b279b2a1593d1a5513d315515dc066aa3a86687a95c3ce0b49e1e70564f8290f327879c1393c3cf6249fb0e1e64f089e84f,0x25c83cbc1e689519dc2a2c6704e1519c2c5c2a33886b85467041ea88c]
set_option maxHeartbeats 0 in
theorem s11l5_212:s11L5 s11d5_212:=s11g5 (s11h 9 1064 [0x22843e788a165aa266047ddbf]) (by decide+kernel)
def s11d5_213:=s11s 40 [0xbb99c1744ddc13dc073979c0d697883cb13c110793c83d824bcb82e09ee0424b62debd65e71b1e4f5c5705b0f3704f0b120f2788690793ca64cbcbccefd0ba65e41e5e7105e5d677705d1cf2c4f0439e4f4211cf2e822f1278b797897454425cb61e612e4f0b11cf2785897893c43473c9fd073cba53212e5e7039e5d705e25d,0x37f705705b224f829044f04e371b7302706d71b8]
set_option maxHeartbeats 0 in
theorem s11l5_213:s11L5 s11d5_213:=s11g5 (s11h 10 1066 [0xb7416e824908a5114a196045188a411461]) (by decide+kernel)
def s11d5_214:=s11s 40 [0x9c2ac10ba99f32b58cd99f305591f305593f3055ee338d1e6dc67cc2ea4f0ab18923855ee189338ba8c49385d770c49b9437713f309091a9b82ac5d4afb323fd971f8282d278282727879ee27879e62782e9b8db98174368282b27eca8227e6e85d2992c4f045324f299d932794cc1893e0c7a13c3cfa13c2c4a649e21a5324f,0x54c2ac8e16e157b8ce2a6157b8ce156cf208ce346cf208ce1560874cce54a0b71]
set_option maxHeartbeats 0 in
theorem s11l5_214:s11L5 s11d5_214:=s11g5 (s11h 30 2214 [0x766f378fd750a3814881db085e299be14c9ebec2885c0a480ed0de216828f7baa253198c1db0ae4c51]) (by decide+kernel)
def s11d5_215:=s11s 35 [0x1b9a3fdcb1fee48ff71c7fb8a3fdc31fee08ff6fc7fb7a3fdbb3ad2bedc8ff6dc7fb6a3fdb31fed88ff6bc7fb5a3f19f44b2f6d58ff6a47fb4e3fda51fed18ff684cfcae98cfcafb3e3f33f52d2d885a2597b6747e53a96a5bd9b1f9c0ee278558273333ba0ab04674c90ab0467]
set_option maxHeartbeats 0 in
theorem s11l5_215:s11L5 s11d5_215:=s11g5 (s11h 12 1236 [0x21abd76915822b15cde44c88ab11301]) (by decide+kernel)
def s11_d_5:=(((((((s11d5_0++(s11d5_1++s11d5_2))++(s11d5_3++(s11d5_4++s11d5_5)))++((s11d5_6++(s11d5_7++s11d5_8))++((s11d5_9++s11d5_10)++(s11d5_11++s11d5_12))))++(((s11d5_13++(s11d5_14++s11d5_15))++((s11d5_16++s11d5_17)++(s11d5_18++s11d5_19)))++((s11d5_20++(s11d5_21++s11d5_22))++((s11d5_23++s11d5_24)++(s11d5_25++s11d5_26)))))++((((s11d5_27++(s11d5_28++s11d5_29))++(s11d5_30++(s11d5_31++s11d5_32)))++((s11d5_33++(s11d5_34++s11d5_35))++((s11d5_36++s11d5_37)++(s11d5_38++s11d5_39))))++(((s11d5_40++(s11d5_41++s11d5_42))++((s11d5_43++s11d5_44)++(s11d5_45++s11d5_46)))++((s11d5_47++(s11d5_48++s11d5_49))++((s11d5_50++s11d5_51)++(s11d5_52++s11d5_53))))))++(((((s11d5_54++(s11d5_55++s11d5_56))++(s11d5_57++(s11d5_58++s11d5_59)))++((s11d5_60++(s11d5_61++s11d5_62))++((s11d5_63++s11d5_64)++(s11d5_65++s11d5_66))))++(((s11d5_67++(s11d5_68++s11d5_69))++((s11d5_70++s11d5_71)++(s11d5_72++s11d5_73)))++((s11d5_74++(s11d5_75++s11d5_76))++((s11d5_77++s11d5_78)++(s11d5_79++s11d5_80)))))++((((s11d5_81++(s11d5_82++s11d5_83))++(s11d5_84++(s11d5_85++s11d5_86)))++((s11d5_87++(s11d5_88++s11d5_89))++((s11d5_90++s11d5_91)++(s11d5_92++s11d5_93))))++(((s11d5_94++(s11d5_95++s11d5_96))++((s11d5_97++s11d5_98)++(s11d5_99++s11d5_100)))++((s11d5_101++(s11d5_102++s11d5_103))++((s11d5_104++s11d5_105)++(s11d5_106++s11d5_107)))))))++((((((s11d5_108++(s11d5_109++s11d5_110))++(s11d5_111++(s11d5_112++s11d5_113)))++((s11d5_114++(s11d5_115++s11d5_116))++((s11d5_117++s11d5_118)++(s11d5_119++s11d5_120))))++(((s11d5_121++(s11d5_122++s11d5_123))++((s11d5_124++s11d5_125)++(s11d5_126++s11d5_127)))++((s11d5_128++(s11d5_129++s11d5_130))++((s11d5_131++s11d5_132)++(s11d5_133++s11d5_134)))))++((((s11d5_135++(s11d5_136++s11d5_137))++(s11d5_138++(s11d5_139++s11d5_140)))++((s11d5_141++(s11d5_142++s11d5_143))++((s11d5_144++s11d5_145)++(s11d5_146++s11d5_147))))++(((s11d5_148++(s11d5_149++s11d5_150))++((s11d5_151++s11d5_152)++(s11d5_153++s11d5_154)))++((s11d5_155++(s11d5_156++s11d5_157))++((s11d5_158++s11d5_159)++(s11d5_160++s11d5_161))))))++(((((s11d5_162++(s11d5_163++s11d5_164))++(s11d5_165++(s11d5_166++s11d5_167)))++((s11d5_168++(s11d5_169++s11d5_170))++((s11d5_171++s11d5_172)++(s11d5_173++s11d5_174))))++(((s11d5_175++(s11d5_176++s11d5_177))++((s11d5_178++s11d5_179)++(s11d5_180++s11d5_181)))++((s11d5_182++(s11d5_183++s11d5_184))++((s11d5_185++s11d5_186)++(s11d5_187++s11d5_188)))))++((((s11d5_189++(s11d5_190++s11d5_191))++(s11d5_192++(s11d5_193++s11d5_194)))++((s11d5_195++(s11d5_196++s11d5_197))++((s11d5_198++s11d5_199)++(s11d5_200++s11d5_201))))++(((s11d5_202++(s11d5_203++s11d5_204))++((s11d5_205++s11d5_206)++(s11d5_207++s11d5_208)))++((s11d5_209++(s11d5_210++s11d5_211))++((s11d5_212++s11d5_213)++(s11d5_214++s11d5_215))))))))
theorem s11_l_5:s11L5 s11_d_5:=(LA (LA (LA (LA (LA (LA (LA s11l5_0 (LA s11l5_1 s11l5_2)) (LA s11l5_3 (LA s11l5_4 s11l5_5))) (LA (LA s11l5_6 (LA s11l5_7 s11l5_8)) (LA (LA s11l5_9 s11l5_10) (LA s11l5_11 s11l5_12)))) (LA (LA (LA s11l5_13 (LA s11l5_14 s11l5_15)) (LA (LA s11l5_16 s11l5_17) (LA s11l5_18 s11l5_19))) (LA (LA s11l5_20 (LA s11l5_21 s11l5_22)) (LA (LA s11l5_23 s11l5_24) (LA s11l5_25 s11l5_26))))) (LA (LA (LA (LA s11l5_27 (LA s11l5_28 s11l5_29)) (LA s11l5_30 (LA s11l5_31 s11l5_32))) (LA (LA s11l5_33 (LA s11l5_34 s11l5_35)) (LA (LA s11l5_36 s11l5_37) (LA s11l5_38 s11l5_39)))) (LA (LA (LA s11l5_40 (LA s11l5_41 s11l5_42)) (LA (LA s11l5_43 s11l5_44) (LA s11l5_45 s11l5_46))) (LA (LA s11l5_47 (LA s11l5_48 s11l5_49)) (LA (LA s11l5_50 s11l5_51) (LA s11l5_52 s11l5_53)))))) (LA (LA (LA (LA (LA s11l5_54 (LA s11l5_55 s11l5_56)) (LA s11l5_57 (LA s11l5_58 s11l5_59))) (LA (LA s11l5_60 (LA s11l5_61 s11l5_62)) (LA (LA s11l5_63 s11l5_64) (LA s11l5_65 s11l5_66)))) (LA (LA (LA s11l5_67 (LA s11l5_68 s11l5_69)) (LA (LA s11l5_70 s11l5_71) (LA s11l5_72 s11l5_73))) (LA (LA s11l5_74 (LA s11l5_75 s11l5_76)) (LA (LA s11l5_77 s11l5_78) (LA s11l5_79 s11l5_80))))) (LA (LA (LA (LA s11l5_81 (LA s11l5_82 s11l5_83)) (LA s11l5_84 (LA s11l5_85 s11l5_86))) (LA (LA s11l5_87 (LA s11l5_88 s11l5_89)) (LA (LA s11l5_90 s11l5_91) (LA s11l5_92 s11l5_93)))) (LA (LA (LA s11l5_94 (LA s11l5_95 s11l5_96)) (LA (LA s11l5_97 s11l5_98) (LA s11l5_99 s11l5_100))) (LA (LA s11l5_101 (LA s11l5_102 s11l5_103)) (LA (LA s11l5_104 s11l5_105) (LA s11l5_106 s11l5_107))))))) (LA (LA (LA (LA (LA (LA s11l5_108 (LA s11l5_109 s11l5_110)) (LA s11l5_111 (LA s11l5_112 s11l5_113))) (LA (LA s11l5_114 (LA s11l5_115 s11l5_116)) (LA (LA s11l5_117 s11l5_118) (LA s11l5_119 s11l5_120)))) (LA (LA (LA s11l5_121 (LA s11l5_122 s11l5_123)) (LA (LA s11l5_124 s11l5_125) (LA s11l5_126 s11l5_127))) (LA (LA s11l5_128 (LA s11l5_129 s11l5_130)) (LA (LA s11l5_131 s11l5_132) (LA s11l5_133 s11l5_134))))) (LA (LA (LA (LA s11l5_135 (LA s11l5_136 s11l5_137)) (LA s11l5_138 (LA s11l5_139 s11l5_140))) (LA (LA s11l5_141 (LA s11l5_142 s11l5_143)) (LA (LA s11l5_144 s11l5_145) (LA s11l5_146 s11l5_147)))) (LA (LA (LA s11l5_148 (LA s11l5_149 s11l5_150)) (LA (LA s11l5_151 s11l5_152) (LA s11l5_153 s11l5_154))) (LA (LA s11l5_155 (LA s11l5_156 s11l5_157)) (LA (LA s11l5_158 s11l5_159) (LA s11l5_160 s11l5_161)))))) (LA (LA (LA (LA (LA s11l5_162 (LA s11l5_163 s11l5_164)) (LA s11l5_165 (LA s11l5_166 s11l5_167))) (LA (LA s11l5_168 (LA s11l5_169 s11l5_170)) (LA (LA s11l5_171 s11l5_172) (LA s11l5_173 s11l5_174)))) (LA (LA (LA s11l5_175 (LA s11l5_176 s11l5_177)) (LA (LA s11l5_178 s11l5_179) (LA s11l5_180 s11l5_181))) (LA (LA s11l5_182 (LA s11l5_183 s11l5_184)) (LA (LA s11l5_185 s11l5_186) (LA s11l5_187 s11l5_188))))) (LA (LA (LA (LA s11l5_189 (LA s11l5_190 s11l5_191)) (LA s11l5_192 (LA s11l5_193 s11l5_194))) (LA (LA s11l5_195 (LA s11l5_196 s11l5_197)) (LA (LA s11l5_198 s11l5_199) (LA s11l5_200 s11l5_201)))) (LA (LA (LA s11l5_202 (LA s11l5_203 s11l5_204)) (LA (LA s11l5_205 s11l5_206) (LA s11l5_207 s11l5_208))) (LA (LA s11l5_209 (LA s11l5_210 s11l5_211)) (LA (LA s11l5_212 s11l5_213) (LA s11l5_214 s11l5_215))))))))
def s11_x_5:=toC16 s11_d_5
abbrev s11L6:=LevelN true s11_T 6
theorem s11g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 5 81 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s11_PM s11_QM s11_C16 s11_x_5 Wp hs=true):s11L6 Wp:=levelStep_fast (nx:=s11_x_5) hs s11_cfg s11_l_5 rfl h
def s11d6_0:=s11s 40 [0xbc68b77858c9f78ec4bf7902cbf78112ef0227de445bbc88bf79016ef202fde285fbcd8bf79717cd0fef1a2fde185bbc30bf78516ef0a2f80bc5b0178bf78716ef0e2fde0c5abc18bc08813c8222fa0205f2050be40617c0102f86205e0dd205f09d1f84e902fae1fc61fc6205f0a31f92205e]
set_option maxHeartbeats 0 in
theorem s11l6_0:s11L6 s11d6_0:=s11g6 (s11h 286 81 [0x39ce1e3dacc94e7552d18a4d54afa3eed4f18f62967dc5bd15ada79da6b6ace4f4dcb8b7b15f4c488c73b4bcc78c7b6e72d31e2b5f4c7e6238ad6b1d6b0fc56b1d66d32d31f9192d235b56d197ca6d4ff472ffdff3b4715ad3eb1987ef3cfe9f0ff3c4bfcbed6fbee714fb7a35fbb7df769b8dbb63db73d7d1d7db5b6c788e2b,0xd918e76bc98f1fb2325cb49893f2aa59cc396d30e5b77acdbcabe9337c26e2473d24a57c9798923f71f972927a51caf96b316624c5918b2ef69a7916adb779ce148e26f88cca65e45b024df17f2cf8e4c84b091c567244848f66b5b54c88c5b130ffdd448f4948d6564d4b7db594c788c4c4b4a4e76131e9243d6b2b2b656de9,0x2d64a]) (by decide+kernel)
def s11d6_1:=s11s 40 [0x11f85e942b85eb62b85e8c2f85e8a2f85e802f85e8e2f861942db60c32d86192a92e0cc30cb6186b9e5b901865b0c30a32d820c325820c327861a22d861a22fa00c32d861942fb60c32f8618c2d8618a2d8618a2f800c32d8e0c32d86192a93e0cc30cbf207f2030cbe0030cbf7858c9778ec4b77902cb778a16ef362dde5c5b,0xa1e3f0bd44570bd40570c]
set_option maxHeartbeats 0 in
theorem s11l6_1:s11L6 s11d6_1:=s11g6 (s11h 221 149 [0xd50d3fb0351d034c06900d101a0033c0659bdf40ce019a8f68198032c6e0638b8eefec718194efddbeb7dc0c901901818eefa06300c574bb47027c05ea2605d0a481862b2ef030cd302d8d02d40620df030c06180c2013402c4d2d2061009e01722f2cfb40c134c0c001341813a02fc05f1a624605e809c19902f005dba3eed,0x7a80f401e603c80788703c00779a381dc03b407600e901d603a807480e801ce681c867da06900e66bf681ca0384065bb1c0d201be6bbc0e4340de1b81c603896eee070bb6f40e0340cd478e06480c601aa0318381942eefec0d201be6bbfb57c0dd340de33e06e9381a4037006d86d036806c9a06c3b9c606600d701acf7eb4,0x1f66f6ef040007680ff34df03f807e80f101f868c0f6340a901f603d407519f681f403b407c80f10c0f401f003dcd03d8]) (by decide+kernel)
def s11d6_2:=s11s 40 [0x78954ac7e255191f9812a87e8150bc4a0543f12a850fc4aa0c3f002550fc25a3e2425a5e1a5444f4034a4f1a5284f6c34a4f1a5184f1a5144f0034a4f1c34a4f042ca4716518571651457002ca571c2ca57165185f165145f002ca5f1c2ca5f0bd04470bd5112b85ea8795c2f4304ae17a30ae17a28ae17a00ae17a38aea223f,0x4ae543712a820a7e2415f50fd52b1]
set_option maxHeartbeats 0 in
theorem s11l6_2:s11L6 s11d6_2:=s11g6 (s11h 243 254 [0x11f1b8fbeed047808e811c67047008c1a08d811a7411902301e7045cd8f045808a870444087010802080450ef04504a45a6f8228045073d994da304400898112343c1114cc110021a041c087b66de820ece30438086810c0216eb7dc10a1190424084010767041c081810234106020ae820829208181020c101676c784dde2d,0x921f38290051c0a08146028a05100a1814202826828004fc09f013d027804ec09d0704e409c0137026c04d409a0133026404c409807ec127025e6bbc12d3412e025a6824e04b1db3fd82566ebf68254e87f634f04a40942dfad4f77049d6e0933b6824a0491d2e0919a09123c1210240047408c83c121023e0470de8238ce090,0xaa814d02bc1c138026e4fe09b25f057409aa7fa7c15b0782b405651e0a63a0ac01576705581e0aa814c02680551d054c099a5e3e70548099015102a0053d2f05399c14c029405211f8f97829a053038262050c3829605280a13382]) (by decide+kernel)
def s11d6_3:=s11s 40 [0x1543780a830fb502178054087e1cb1f801cb2f821d50de3aa143e801d50f2007543ed40a52fc2a85e055031a81540c6ea81911f90540c7ea818a1f9b540c7ea81861eaa06187ea81851f80540c7a015031f87540c7e0c7a818fd5030a69fa4540c7ea81ab1f9e542f3ca818fd5030519f88fc3178112a86e255111f9012a87e,0x18a85f7d50bc00f5437d4b05f9d50be0]
set_option maxHeartbeats 0 in
theorem s11l6_3:s11L6 s11d6_3:=s11g6 (s11h 307 324 [0xbf41667417c02f605e86d2fb82f236d4d7505bd9d5f331416519aa0b2017802ee05d80ba8ce56fe1ff416302e833d41580e0b9a3c17202e205c00b7815867cf05b8732f416d7416c1a0b5fce7505600b5016b1a2a0b501621aeb9c16902d01c16702cc0fcd7505940b2016302c41e7f82a205843933c5415008e0b0015f029e1,0x960c195678f492be58cf99ec194341931c2a0bb817402da05ac0b48706140c1817c02f234d4d450648712cff05c40b40d5557cd6506440c48c851c190031e06380c4018d0318325418b031406240c40e3505d80b601677417b030ece0c303c185030405ec6c282e006119c1830304365418107fd06000bdb382fe05f9dfc17d7,0xa8034a06608a73d64b19833727bc904a5ea984a5ff3834ee82dc06980d2819c239cf5b30a41a17892f97a0d21a0bf817a09b8346b76db9f3c1a1741a2033606840bf0bb7bde7833405e40cb16cc2931141a0146b724a45067c0cf019d033857e387376419b174ad0f8c19a033206601f4eba624f6d2fd51cdf9f1261a8e0cb81,0x3f2db120d738c962a306b459296ca0d61a3833c06980c014cbd906885d5fd24b754136a7ac970a3835606a8866dcd99ed25ca8c19a035005f0aa5fc83482054bf52e0d481a502f64eae604f660ab41]) (by decide+kernel)
def s11d6_4:=s11s 40 [0xfa212207e241881f8412207e241ba5f243ca5f2413a5f24b8bf18917c905197c6cc5ee2a17c25ea17825ea223f2898fd44d117d0544477d950be81a3f40d405f4150a1dfe542fbaa85f2271f913942fd40a12fe2a85f0f9a85e055061bea14187d6d5061f429ea17ea0b697ea0cac7e1ed1f8f68c2f82a828df5060a3e98a857,0x40205f25a081]
set_option maxHeartbeats 0 in
theorem s11l6_4:s11L6 s11d6_4:=s11g6 (s11h 225 146 [0x6f00dd9a0c28121022202640dd27f836a062407a809e0372062007a009d01ec06e009500f201b0026c0799b03c5d81341c1b7036805280b801b6036a0fb76dbd061c0c201490368cfd830c68368ce0c18120021c035429e0d981b2741ad47e065018227047c086841b1033206c80d8818102521b60d801af01ae035004b85bef,0xaf80b501665720e480b43bc1c73bc1c835de0e380b00388071c09700fc038c037805887f838a37c1c4038668322071009680dd015e070cd07043832003e805600ae0ed07080c7812c01f2036c05680dc015607040dc819f33ed0700056818e029667da3063407c00a8031606fc306f80c6012b01ee06f405480da014e183160,0xe6e0ec9b1e0e6bdc707740ee1a0ea01db0e0ed01d927da0ec01cc0e0eb81d627c1d5341d20e0ea1383a6ef3f41d20c1d10e0e823c1cf77d07380e681cc0fbf706e80d981a90340064c0c9015f025e03fc06f80b60396552ef0728]) (by decide+kernel)
def s11d6_5:=s11s 40 [0xf342440fc809103f1220ada7e2440254dc4ae103712b840fc4880829f89100e33f0ce92207e2415e40fc42b178910ac7e244191f9812207e8040bc4a0103f122050fc4884a3e1c2440f8709103f122030fc009103f120dd207e1712440fc4827481fa312207e044881bee102792b840de40414be15e40be42b17c8322fb0205f,0x24402a4fc4881637022440dc089103f122088fc4882a3]
set_option maxHeartbeats 0 in
theorem s11l6_5:s11L6 s11d6_5:=s11g6 (s11h 182 86 [0x83c7c707f49f07540e93a0fe01fb03f407e40fc01f727c1f403e007a40f381e503c607843c783ec07d40fa0707cc0f907183e207c00f79a0f701ed03d81c1eb03d407a40f41ad052c0f393e0a381e627c707940a4bad0790383c64f83c44f8e0f0ba0f001db03ac077c0ed13f83a2073c9fc797db9c1de741d3039c1dbee38e7,0x3f608800f9821f043c1843a07e810e07086c10d1a10c9a10c07085c10b021503f207b4d08509fc7080c0fb060f6021327f1c211041808080fa821203e61c70844108071c20f041c08340ee01d4041807ac3841608280f881ea6708241040207040c8f83e80180102b3cbf8408080c10101f4761008708000ff81d80398f707f,0x14c2230444082c0fe060f70a6110871c20a]) (by decide+kernel)
def s11d6_6:=s11s 40 [0xc2f927818fb30913c44c246f241ca5f093245f100891ac402246f11709e2095c37881052f880af2fd61f92ac5f10b8bec07f087e22117c9422f88ac5f10c8b621917c412647b6020be22016c4402f882500f6492174412487d2490bec0917c91a2e882468fa48d17c412187b002091ec412d07e104831f89100d13f06792207e,0x93]
set_option maxHeartbeats 0 in
theorem s11l6_6:s11L6 s11d6_6:=s11g6 (s11h 259 548 [0x69cf9e3d1979b8dbb6de5d4bc98fedb2f58f1f2f11e3da9fb11c63c56724f4a19592e245dd04fb8ac84a39692efd6b2eeb373f38feafdc9ca395ae5e39c48c9494f31fdcbc47cf2f1ec94fbb4c43c56b598f2949e710f15ae3c3c57a673f764f4579f7c8cbd6b39c4fdc766d8f97adabce3129acfdda1e2d5f45ab5ac70fd6d1,0x2bcf15297ca592f462a5efdc75ab95f2582960a39995f286452cb1981346534b291d6b5a195b2b1cdc9194f26656de644d592994a651e3f4fca4999432965648ad981352456de4a757531e644cb9eca75752524f4a9911d54bd9572fa475ad6b492de53f9dbee74e5a7b4f8f49c51ad44b43f1ec69371b76c564fba]) (by decide+kernel)
def s11d6_7:=s11s 40 [0x41165f091245f2420a5f0f91f920f92fc40af2bc42415e778958bf11917e2302fc4805f2413e5d2413e5f241825d241825f8848a1dc1120c6b044831bee062792b818de18414be15e18be19916c3322f920cc8f700316c9400c7b241861ec0120c7b2418e5f2429a5f7c3f24f8bef8317d8062f92905d2520be4a4063e92785d,0x78244f2]
set_option maxHeartbeats 0 in
theorem s11l6_7:s11L6 s11d6_7:=s11g6 (s11h 192 654 [0xea98933292574922b133322482ca6a4e53f332926666ea9f9553131cdd52d3e64d4a594e2b5acea766534918a2efd177122543febb8d59e32764d55299e94731e9fdcd55e527e53c96b732f3d1eff73697958e37fd6b3fe2b5bbdbb7df7f92d771f768fb87fdf5238d7ff75f6d1775fb9ce3c462b68e31e2dffbe8ad7d96ca3d,0x2b39c4c9c9e4a792bbca693a98e37fda63a74989ff97cf9559affedad8ed1d9ccd3d4fa6ee2b5f569d65369b3e2b391459f13894ea5d7eb19b46336ad729a9baa6]) (by decide+kernel)
def s11d6_8:=s11s 40 [0xf4e00247d004861f4012147b2410bc009043f12085f004941f890e2c6f044871bc90e09537dc1c4f257071bc708297c707197c674717c2bc717c7322fb01c5f243a51f4e121c7d004871f40121c7b2414a5f2442a5f2430be4870c3d9628fc916297c716297c90a2f921c28fa482bf41df4562fe8645f61a0bf03417c9682877,0x2017c012807b004a51]
set_option maxHeartbeats 0 in
theorem s11l6_8:s11L6 s11d6_8:=s11g6 (s11h 173 596 [0x4285cc770bc817502f105b2770bc017182e12784c8185aeec617782e005be185dc0bb41763b0bad1e17282da0c617502e905d00b9c16f02dd4785cc4e17282e40c2e307c2e205b00b84170070b7c16f02dd05b80b6c9c2da779fa4128c2d605b20b5816c1aef6edf7bf7770b5cd0b5834f1c2d5478c2d404c00aa016995caa91,0x9c31b0634e970c65d86048f0c6018bbb31218b03e180b7ccbf84943150600ecbe18a0313418bd0c4817f938622efa30c40187830e061acf0c30185ab86140c241840307060ca12182830404d20c0c181030106000bfd42426917fe851c1c2fe05facf0bf142426905f60be817cba17c02f705ec2ffdf42f567e85e80bcc4]) (by decide+kernel)
def s11d6_9:=s11s 40 [0xd384851f490c147d243051ee91227d22428de10e4851bcc122b98245f304851dd3122ba62428ee4855cbe00917ca047e48a04be50228be48717c012a06f3c489e00f123792b05f9c48be0091637800448de00904a9bc05c27802570de00414be0038cbe33a00be002bcbe004ccbe02b17c0322d80645f004991ed8002f80805b,0x100517c90a947]
set_option maxHeartbeats 0 in
theorem s11l6_9:s11L6 s11d6_9:=s11g6 (s11h 306 328 [0x6ae860c372ed0c99d85f6ea7ec204672fd0cd0199832606640cc4198032f06220b6817d02f7047a0bd0197032d77dc23d05ca0cb0d0a88ee195832a06520c4417283057b976f7d0ca01938259047a0c101930b864a0c5819233c2697432306440c84190031f063c0c7418e13862a0c49d86060be417b023c05e668458079421f,0x6860cec19803210f7fc34a06920d087fc32f06400c4c18a3b0ca818d82e6061c0d201a3ba1a33b4fc32906340d145c30d27e86500c6018603440e5c34306840c409e1a08340067e0c41d85c62e18582fc05f008f817a82ae045aec23e064e0c5c19f3a185030917e867a0cf12fc33b06100ce9de9797dff86700cdc19b030706,0xd9c1b3036137de1b2836406c60d881b082db0c36006be0d781a6835d6be1ae035b06b40d641ac035705a868c35606aa0b541a602d406a81c2d506a60b785fbe862c0c980e603524bcdc3515bb7d86a00c3d1ed97869e1da34fec34e4bc34d06980c3c3efdd386640c8c17f034b77a195832503cc0799d864ae970cc419102fd0,0x69fda70d9c1ac03260e5fbb85b641d7de5f0d849fbf70d5c172061ba835005c41f5e1ba037306e4eda34f0d7c3869c186e20d781aaa5e1b8036f06dc0db56f0db01b58363361b5036906d00]) (by decide+kernel)
def s11d6_10:=s11s 40 [0xfe2245f2430b1bc112186f2430254df70613c95c186f1820a5f181c65f19d185f0af185f18c8b631917c90c647b8030b64a00c3d921928fa7090c3e920a72f9216d2f8aa8c2fb0185f2446e30fc4b01789602f92c030fc4851637822428de48504a9bee0a2792b828de20a28be2838cbe33a28be15e28bf58517d90a2fb0145f,0x2450be49b143b920a12]
set_option maxHeartbeats 0 in
theorem s11l6_10:s11L6 s11d6_10:=s11g6 (s11h 211 857 [0xc50389763a2cb9c3c388070e0e19dce1b8065e1c2865a437b06f00e109e1b78a4d4c36e0cbc383278e1ba038206ea973d86da0d941b00dd66f32f2e53c70dc4c52974a30db1931d3c61c0a5f86c80d8834f0e001bfa5f0df81b1837d06f8f70dec9e30de81bcbb4e1b5060ca78c3733b86d2187234f0de01bb837606e4e86d01,0xa3ea1c69387500e601d393874c0e941d23387460e5c1ca23ccc9411438707440e84d2e943a0073e0e781cea64a7e921ce039b208a90287186a5cabb2c26a1cb1bc870c4e41aaeca90a87160e281cd339390e541c4839907300e5c1cb2ff872a2721ca3b1cffc990e4c41af7d4e41a87240e44c5a87200e3c1c7038d07180e2c1,0xec4a87660ec8d87620ec1df43af075c6c3ad77d0eb01d5839e7439007540e741d493f0e3c1ce1387f438e06ea4b54399170e201cd93]) (by decide+kernel)
def s11d6_11:=s11s 40 [0x922785f922f864922f9758fc917597c9362f9c2458da710123a9c2412a6d38482bcea709563e9c24c8fa718123e9c2500fa709163792e05f0ff245f388091dce12095379c0af2b9c2415e773958be71917ce302f9c805f2439a5e24d8b1bc1126c6f24d8254df71b13c95c6c6f6d58bed9917d8362fc06c5f3849b1d4e126c77,0x30945f8128be48a4a3b85c]
set_option maxHeartbeats 0 in
theorem s11l6_11:s11L6 s11d6_11:=s11g6 (s11h 158 948 [0xbafc76be8a3369beaa32fac6713d98f4df25129bcea6f928cbeb5c4dee5cef7acbe9828cf95fbcbe32faacabe8ccd4518f197c5e75333b31de251e714a693998f1f7ffdc8554eb3f73fe5dab4ea6b3c15e052f3731de155d4de05b9e778556bf75f6b2c55271eed28ad63bcf264256d3189c4f3cf4c667d315e4c569335d5a2d,0x527d16cdb580153ccde693c9bc91f25457d8b53afa8729bfece7d15a10bafd7d8c993f15]) (by decide+kernel)
def s11d6_12:=s11s 40 [0x72450b1bc112286f245151dd01228772450254df70a13c95c286f281c657245038cee482bca1dca562f94645f6050bf00a17c905693c9056943786992286f25f0bee8917c6c4a17c915a943f1209b2f1209b2f9209b287e2528b1b494a0953692ad28fa4994a3eb02528fa4a04a3e922eb2e929458de4a504a9beb4a2fb2945f,0x1809d97c90de97c6ec917c9140d13b86792287]
set_option maxHeartbeats 0 in
theorem s11l6_12:s11L6 s11d6_12:=s11g6 (s11h 168 1002 [0xf957e559f1004207a5f1000d881c1fdc7459440d08186fde3c40b081497d9f85d44090810101c20304050808100c201074ad440108001ebf0ffd2fc3fb07f41ebf0ff92fdfa597e1feb0c87ee0ff01fda5fcbf0fe81fc0eb50fe41fc25fbf6a1fb03f707ecd7efe28f5f87ea97e1fa07afc70fbcfd2b7da70fcc1f71dc4a6931,0x3885ae8858e885697c42a4be20e8409085267c428084e109820404250848108820c04140846459441a080e1c4220842712e24a851034210041f08321078203041d081e2c1440c0838106c20d040508321011da7102d9c40308301048ee5dad79f7105c20b04150822e881c102820a0ddb4e652f6209a3c40208241045d88201d,0x1f5d]) (by decide+kernel)
def s11d6_13:=s11s 40 [0x7c020727c04872fba7c02f899c02fc2805f2500be4a01637822500de4a0223da02500f7002549e4a004a9bee402792b900df00414bf0038cbe33b00be15f00bf02b16d8402db0805f604a01ec9402d5379220727928040e6f2490e5f24e965f2502b1ed90fc9322fc0645f13d645f6027a5f2451a5f2cd245f246de5e13b645f,0xd2017d0402dc02d52]
set_option maxHeartbeats 0 in
theorem s11l6_13:s11L6 s11d6_13:=s11g6 (s11h 243 1067 [0x1f4fd8890111dd10fc223129511142223b110cf72bc6a1f4a97b1108ef19a88821100217043f087c10f421e23858e17b10ec217043a08721e34510e021b8710d8a6a886ab52a82a7749637510d0f7ab38a502886610c821895154554dc4303bdbb7d7b97bf77710bce92bdcb2f7710b8e92f69def57797d77797bbf63885a177,0xe2300431589117d19288bc6cdd3a26aef1aa88ba97a71114ef1aa8882ec7117022d8438368a2a7bb8ae3ac6cb6f2f6222043a2710bc3c6cada7113c22d14c88b297e21b8458086c4e22bbb97c4562d4bb244557622a23e375b7d445308a466d5a05295445108a0113c227044208761134226044b339b322251ec54a1444926aa,0x2711942360465179cd2235846a08d28c96dc511a0d88c84315de3359788ba119c233045b3686aa7bb2a231a345b755b11989c46527119423213a0aa3b7b8fc7cbc46327edef51fde3e2241de2f51101d8e223843976388668c1445e08b8116422a8432462a227846208c24]) (by decide+kernel)
def s11d6_14:=s11s 40 [0x180227b0045f6088bec1517da302fb0405f6090ba907ec1217c20f98042f041fb0085f60487bcde1d6489ec03ac91bc90eb97c654917d8122c6f600891bd82b697d804a93d81209537b0b84f6170bec095c37b01052fb00e32f8ceb02fb00af2fb0ac5f60c8b6c1917d812647b604921f5812087e80589e0a013e0222dc0445f]
set_option maxHeartbeats 0 in
theorem s11l6_14:s11L6 s11d6_14:=s11g6 (s11h 288 1133 [0x2ab3b3ba56bb5272658563950cb42a3a7afd999ab23d92d58e593158f51eae5f8b18a3d197cff8ad885190d7ac42a7ee355a2947ab93d56bb9c8ea4259055f7dddc571c2afaa3d5c4cb1b2af6b21a878c6aa2b632b3ead7555ce6a2b647ad36d5a5779e565ef36d5b54f89560d59e97245d9f4e7b5c9556b541461c515b7da71,0x195d45cf15ac05857fed66ba4a97fcf5d715ad6de5a955f45d857956bfcaaa5fedf5b76fdf3f6425e8b66a27a6c487ae99ad7bd4931f2d58b562f7d9ad4fcd99552be6a652504da91effc4cab02dccbc9ff4336e4d458a952ce190f66d57d14737e4734caeacc2d799d7ab376d14bb952a67aa590fcf5522be9f9b721eca28cc,0x1464a1515f767d35655e752128a52cc64b3d2f5deb93ea4647a2be98f57932654726b5ae3ccf2a564ccf73878958a842a96acf2dbb7df67f5ce1e340a94915aca753294f5541152a55]) (by decide+kernel)
def s11d6_15:=s11s 40 [0xd92e2fbe645f24c8b1bc112646f248991ed012647b56d645f6412a4f24c8254df71913ee322f92b8c8de20ac8bec838cbe33ac8be15ec8bf59916eb322f92acc8f62e6489e2e64991bc9bc9323795e922f924892fc01fb00d12f867b02fb0dcf2fb01ef27b00eb27b00eb2fb01d72fb03452f9dbb02fb01952fb00a92fb02c4f,0x122d917d924497c555917]
set_option maxHeartbeats 0 in
theorem s11l6_15:s11L6 s11d6_15:=s11g6 (s11h 280 618 [0xcf78fc7d713a827484e809ce1398272abf6b84c4a409c8138c26f04db362459dc4c907e7896e14ffa27104d809141215d4fc4c8098412d825a84ab76b89c4137424484c709681385d125827004df09bc1374259ba26e04db09ae124426d04d90964136026b8488098c12c55d3f376c4ce09961210ee26283f3c4b009ac13543d,0xe276050c0a1610d4ee28505090a1097c45a0a0e1418282bdc5040a061408280850009fe13f814604fd070e13f027804ee089a13ec27d04f909f013dcee27b04f5769c44609e813cc27917485220e302218710f421e04300904db3b644f1085c13c0243877713bc27704862713b4276043507ac0b6c2758710d816f046537d864,0x4a90a38145c28685070912148028f84650a36145827f051e07b01474217a5e28e051b07f60f5c1ce03283b9bf44810c51a0a3210f42789dc4f409024e28c042f0e21e05170a2c145428a05130a2410b81cd8327055e23227684eb2d912002170713bdda7934a15085110a207713cc240050f3bf638a1c77122427f04560a1a97,0x1424218852b0a5414a02949b14a02939dc5050a4cf70b68ba432c4bfdc525345243b8a4614884eab495d3d31484eedf713e42423b13bcee25384f8090613c42170]) (by decide+kernel)
def s11d6_16:=s11s 40 [0xc6fac12a4f2558254df72b13c95cac6f105ac5fac1c65f19dac5f0afac5f119244f1192558de48a4ab1bff122bfe245ffc4ab1dc3a4915c3a49563b925e32f927958fa4b0563f320d12f867b22f854b22fb22c4f04c89e09917d1322da2645f64a8bed1917d0322da0645f173644f173645f26f644f65ba25f2bd645f64bca5f,0x60ac5f2558b1bc112a]
set_option maxHeartbeats 0 in
theorem s11l6_16:s11L6 s11d6_16:=s11g6 (s11h 308 1291 [0x8298052b104a5315042a0053d0a6a14fcee293053e0a7a36960cbb8a783654d9514d479aa84abba8a7698d453a0a6614c429c85380a6e14d829a9f48a6814cc6c2ad2aeeacb2b56a8a5e14a4ee44a908bda78a4a1484ee6c28a6414c4b52bbca6e6da8a5c14a8df48551bbbb9b6a2880530104a6d28a5e14b4297052d0a58771,0x559538bfe45560aa46f67d8f4e29ff99957854fd3ef0651561d155c2ab27c515449fe69f15542aa05530aa460145510aa0153c2a7054d0a98152c6c28a8214dcb6abc2aee6edf4875ecd856f22a51dc5400a6c775b95e2596d6b056d3f2215ac8a921521da7c7f33abbf45470a8c36945350a8a76d45440a86aad45420a6814c,0xc94e2b4bb92554b597eff8abecfde4cd5293f67b0fc2970a579a7ef02515783fd915602aa93c4fbc0d455d0ab2e8aa815a02b385660aca1591332b2667f4970bd9aea2b0056321ca2b130b5cb570b5edd40390ac215802afaa65cadff439532598953dcf04515782ae8d75fd22ab85530ab8156c2ad0b4ff9c3170c54f93c154,0x570078ade15b8c2a8ada253de00a2b4055c757b515b01e66a93915adde02a2b3874fe7855f170850f6c55b743f74a72f29f08515982ad3abeaf29c257b6515942b0b44cfcac1a989ed3e12a2b22cd5d733caafca9c56a210b2fc5607]) (by decide+kernel)
def s11d6_17:=s11s 40 [0x4a93c674904a9bc105793da05795caac7e4523f2415e5f2415e58de0890579bc9057a23bb42415e772415e12a6fb815e4f25702bcde33a15e5719d2415e772415e20a77245565f229245f2417615e7dac589e0ab13eb222fb4ac5f119ac4f245ac4ffc37fd58affab17c3a46e1d358ae1d358bef07ef2b175e562fe01fe0ac5e,0x121092f8da922d8da922f8ce8]
set_option maxHeartbeats 0 in
theorem s11l6_17:s11L6 s11d6_17:=s11g6 (s11h 203 1393 [0xbeba4a2d8f7df5295a84f7450f6d266fd0f17c08b8e2eeab3fc66d8f13d9b68d2f69d1354e288aeeaa0ad8665399f4f7650f376d26b3e878c06b24af78daf3eb8728072dd9415a0a52a9389ecc4e694a8c02b23aee8a0ac8466d3b98afb6edfbf79e0b700607441585cabd89ee2b9f70505603d5dcea330f1b76fb9f9f54f8e7,0xa4cccb99265511552d65f7ffdc5271326547935e4d4474e4baa1ebee7fc569d9f5cbeb272cfbaca27317296195c955be8adbcfd85d6a8515ff6f2e44af3212465b5597eb39912a9da8e40ab89b62b2fd7132816e6b92efeb13dfd456bb1d457602b84a2bf28b7ee5a75c497]) (by decide+kernel)
def s11d6_18:=s11s 40 [0x47e4ae3f09b1f921052c6f0448414de48414254df704149e4ae0829bd044913d04490829bd37c90829bc91f297c95c917c904d8829f838cb13d107195d45c7e76a3f241c658de4910719dc38c2549e4838c254de20a1c6572420a1c677517245f3b5245f19d2c4f1091d8848fc6d47636a3f09f1fa8a92278ce922c6f242125b,0x5192570de4856ee1bc908197d464917c108293cf9]
set_option maxHeartbeats 0 in
theorem s11l6_18:s11L6 s11d6_18:=s11g6 (s11h 203 1289 [0x216e02c405b70b6c41d45845ba71ecd658c17a2da9be9aaa2592e78b145b00b5e16addb3e2da25f16cd0e28b6416c4c528b6016bcb22b14ae9ac38a2d71ffaccad16b4c5a8b5816acdb16aea2b5d2567d6558755ff8b5416a52f8f69be96fa5168c2d0058b33ea328b50169d2f8b3e16682c505865f6b7da8b4c2c945a50b481,0x7402e785ce20ca2db107517357ea8b06df22e5059c0b9817242c1afd516608428b961eb3db3f7eadfaa38b9016e82e39bed23fb8e2e505b937ee2b53bc8b9216e02e405c7212a2e30f05ec5c14bf17182e29d2517102e18f15efa2e105c167e8b7617012fc5bd0966bde45bf0b7c16f4792a716d42de25f8b6c16ec2dd3bc8b7,0xb41451276682f474fe288bb0fe9c4bd14402e985d536e8ab6995a5d45d40ba66dab32ba4b2caeff95d69a51749bfe585ce945bb20aa2e899f1]) (by decide+kernel)
def s11d6_19:=s11s 40 [0x263f248265f25c8be483b4be8091637824048ded10123b92445f404911dc90c7e8090cbe4890cbe3c63f1e3405f1e3245f2410a5d4048214fa48214bfb09177620247dd848be1c248be49d4cbeea248be49104a9bc92a09537b42412a6f4048254de2d2489f71113d05c278818bc95c2792b888de8095c37921032792b82066f,0x6848b1bcc9c7e48c9cbe8]
set_option maxHeartbeats 0 in
theorem s11l6_19:s11L6 s11d6_19:=s11g6 (s11h 227 1494 [0xeeeadac2938d5a155ac7158eb58e6caa75c26ab693565b3594d7536154f564d5af56cd45b355397b7c561159b16ff55fb4bed28ed315d4ea34aab8ea2b71562a59916a75db541df350ab5b66bd22f6d228e9fd3fd5932d5865150944f551598eab5e4e6c988a62a994a9faafcacfaf8ebfd2f8ea0af0714f943d661aa71f9851,0xea23399527538ed484979139944e733f9969139bd0adaa8ef22dffcf16d053955262b198be6b23ab7efd6edea2f229ff432e26355ce956dacf35f7ef095addc576147352c64ef56b5727735999612df6d5d46b1daaef356cf4c72ad1f3251593955273ab32ad2aafee51ff93a9a93fe63ab30a3f6a8ed3fe63ab30ab5697de5,0x535994caad28ac2160926a2a649250858394d610a9448e10a83f9]) (by decide+kernel)
def s11d6_20:=s11s 40 [0x448db981123786c8fc906c97ccac7e65648be4b717496e2fe6245dcc48be4911637822488de162489e1624911bc434922379308fc913097c985117c5bc7e2de48be2de88be4ba1749742f92e888fa49c1749382f927088fa4825cbe49516379244a8ee80917ce1c7e48e1cbe6ca3f365245f242465f2419a5f243065e089244f,0x896e37e60]
set_option maxHeartbeats 0 in
theorem s11l6_20:s11L6 s11d6_20:=s11g6 (s11h 220 535 [0xc3417f02ef05be0b1e14f828f84cf08c20864d6a8c6e18d82f505c40a8811c57fc6350432150c31a06330c340b782a1047036ff8c6418c4d72f6267062e0c581c6280c6014f4317862d0c3610c421a8ff85b60c50317062d7bf44250bf468c5818adefd18a838bf218a436dbf1c6290c5017e1d884868e31386260a781330131,0x608e8192c320863a0c661940327864e0c9a6fb8f6850c086c5ba8bfe1788385bc086c232864c0c96bfe32506490c90191c2df85630b48118832306450c88190c10d0b851c26f0bfc17842df85900a4011883190635043411943210641086c190031f85fd0bbe1498268063e0c7a68bd618f0d151431d863a069418e431c062f0,0x330065b043e197c32dba32f065d043c197032d865a043c77ebb8fefd1965d1955db5dc6583bb465774656043ae8caa08742e3054108de194032506400c7219502a0046e0ca6189432786490c7e18e038ca414fc268821c0438151c23a871930321063b0c6819442e2854]) (by decide+kernel)
def s11d6_21:=s11s 40 [0x630b622630be22628be0044cb60044cbe22638be65248be6c648be4b754bfba648be48cccbe48a1cbe48494be33e48bebc23f24bc25f51d1fa8e922f921472e921472f885922e885922faed8fc92ed97d7647ebb248be48994be486bcbe08913c3bc5e483bc9e1b22f041b24f241b24f0448364de656089e6560891bc112dc6d,0x22690bec044cbe22]
set_option maxHeartbeats 0 in
theorem s11l6_21:s11L6 s11d6_21:=s11g6 (s11h 224 1627 [0xa3916a4e296aa6529e0ab6ab68b0e2c3cb2eacf2a110866a04421e67026355a7d6b35b617175dad7a25e917de5f8141e0440a33486680fb256b56d95dc6670cc019983329dc6600c50a9f8cc62314ca53c156a56d56225e897de508800f0022002c21c6620cc6198832f22854ffb87946637466443ea331866ee331021f0cc21,0x19e83a1aa38e33c867936ba28e33c06770cec1d1055cd57558c965fa20a33aa5f8f2f8ce85cd46734be33890e55d95b2fe5fb75fcbe87aaeea33902240ce208912f088c9c7088c9c2220e9c67004441a719c03c52a9fc3eb10280a8015113592e25fc8cde19b8336866c0bc8355b55b4519ad19acceb462d3cb592daeb8aaed4,0x78d1a1a3172a84861a09de7e8d161a29ee121867e078d126e78f1a21d19fc1e343bb19fd1e34f1a1972af6342ba34206830cfece341067c3468174dcbb7a340338519fc33e067e0c67d7633e339be8628cf6]) (by decide+kernel)
def s11d6_22:=s11s 40 [0x264fc13a40264fd18804c9f84b48179064617d064517c020c97d064717d7d47ebee3f2f328572f3185f2f3145f2f3005f2f31c5f0427e4b0427e4f13f445f13fdd92f89f942f89fb62f89f8c2d8013f2d8013f2f89f8a2fbc13f2f89f902f089a4693c44f75cbe226f665f113044b113044f113445f113405f113285f1136c5f,0x80804c9f88140993f10181327e0040264fc1ba40]
set_option maxHeartbeats 0 in
theorem s11l6_22:s11L6 s11d6_22:=s11g6 (s11h 139 1678 [0x9f1f380c04920a08739a594f2931d44a6959ad2c88e2b689ce66ef7ff88a84d27bea9bc59f14f87288d3d63afa5c77fe253118f7ca2b99dcf673389a7a62bd357d5f4e2b5b6a79fbd371b71f7eda313ef47dce63d8f47ad11d6b4f80c05ac769a7c4ea64255f1de7b3999691dd054f4ff27b32725a479f54713a1576b28d54ab,0x5112f8286ea390508]) (by decide+kernel)
def s11d6_23:=s11s 40 [0xbc604c8a3e8c099147ba413228de60264ae60264be6026451dd304c8a3b84c8ab97cb14517c01e0993784cd82fce0992f80041326f0030264fa0026451ec204c9780040993f00785f0438264de38a04c9f5b0e0993e801c132790038264fa00704c9ec294264be42a1325f1c30264f63826451f4a04717c1100993710099447e,0x10c0993794181327d6c30264fa14e1325f16d0992fe00992f60181327e4830be0826451]
set_option maxHeartbeats 0 in
theorem s11l6_23:s11L6 s11d6_23:=s11g6 (s11h 148 1725 [0x359596dbe2da67cffebeff7a5949236f93919bbff794edf25d7b1775ff0a3c4d26b3ead56ccc91c48a5177b984d5754fd74ce90fcf9ea943ffb28979412c667c83981e8b4c16e04d2eaa99522deda60b73b9ef39b3bc28fb8a3f0aad6ef99914987ddf5c5916f62a39792d25ca87f70510f8c76e51d1ca4901500a30a60a286b,0x39d5986547365b157415c85403908e264a878f60e901570e706d9de7ecd5c4d1909f7fe5d81466564b485ac398e9]) (by decide+kernel)
def s11d6_24:=s11s 40 [0x976105197a105197c1100a3379c201467d0c4028cfda880519f837428cbe2e21465f09d0a32dc60a32dc60a32f9b0902fc8205d8440bd08817fa04c97dc04c97d7e47ebf288be8026511dc264214bfb0264bebf63f5fb405f4050264eff0264bee8264be1361325e09b281327e09f285f6c50264ee1421325fc41325f2eb6c5f,0xd01465f881465f101465f3610a32fc1a85197e4051]
set_option maxHeartbeats 0 in
theorem s11l6_24:s11L6 s11d6_24:=s11g6 (s11h 141 996 [0x437603e37806ef0dc86f631bb837686ec0dd61b463751bff6df71ba431ba09f8f8dce1b99dc7b478f1b943721ad41d49251b8c35f2ff936aef1af4322affbbd0a5b7d0951b887fcd1537c6e10c203ffef1b8438d241b803fbc6df0b541aa034899f1b7036506a6422a36f19f67c67cfa8dba1a3c3483a651b24352046a50d1c1,0x376a31bf9d8dfa68fb1bf19c637d86fa3538df68f68c6e50df41bdc37706ea0dd28fc6f90de41be0d1b9c37b86ed710adfd3e1f8dd81bd91ff7ec637a86e60de86b46e50c6f30de41bc]) (by decide+kernel)
def s11d6_25:=s11s 40 [0xbf1b517a310305378809027c6101206f2091e5f3c1205f8c40b1be302206f8c4251f4e46207d0840bd182103f04205f8c1881ea306207e8c1881ec446207b8da881fa333e97e333d97e306e97e316397c5c6317e30f297e304e97e32e2dc65c5f0a32c4f041464f0a3445f681465f0a3285f381465f0a3185b001465b001465f,0x118316e3062f888c5b1118]
set_option maxHeartbeats 0 in
theorem s11l6_25:s11L6 s11d6_25:=s11g6 (s11h 217 1791 [0x6decbe273b9cb95ac74f80c01ae4e4a49b93927a680501612e7a10213ebcfe724fcc59e839815ac06377f5aca480bae9b911d6bf99690161dedb9fdb9c72ff9fcbcbc91d71eba715f446beae5f0198b5ad3f6d5f46b59f56d118cb4bee2bead6d9b8e5e13b9fcc0ca04d01ec6231ec6253108bcd118f6b0fac22c3463d9298f1,0x1b8dbf68a73f8fbb7b331aff13efb8ada48b73a4c7a3eeb71202b82560f56c67dd79e02c005776263d4d38c7b99490788b2405a03c41e6793513364701a820340663fcfc80cc298e527b188ca65255cd0919cee]) (by decide+kernel)
def s11d6_26:=s11s 40 [0xd102ebe205e7c40bf18344be19f18bf1b76cbf18c149f184049f18404bf1923cbf19494bea4718bf18f04bf182a4bf18b13e30227c6045f8c88bf19517da462fc6405f8c27a5f8c2765f8c50bf1a517ce462fc66c5f8c30e5f8c30bf18516e30a2f808c5f8c38b718717e3682fc48c5f8c10bd18217d8462fc60c5e]
set_option maxHeartbeats 0 in
theorem s11l6_26:s11L6 s11d6_26:=s11g6 (s11h 249 1873 [0xd5d8eab5f6c451b116b8d3f6bed8a3d5b6de3157db720e005733ec947be02f7b69994fd94fe6568c466665acf714b53c63d8ffea8259c8adbdcd225dbdacc058773c6b39ac84ac90fb489518f6d585d02d2a642d374597510b18bae2b5ae44d4ebe6ae78afb1640572f9109a4ba494b7a3d107384e405804d25ae1c87e38ad7d,0x62b23d49858f68d6392ebeed12357bf7aeb5aebd701683e89cda6da71e7b3985202d005974271320d4875e80b2ecba39552d25acbf98335e61ccb99f35e7b5c4e6d6479c909e8ad94aca7d647ac256be6b80b2e89bb733c9f63cf5f2e65602cbadfb98fc57decb9493d3652ab9b7d53f912d65ecc49913d1d7b2d457]) (by decide+kernel)
def s11d6_27:=s11s 40 [0x9713c12e2fa25c5f5ca8bed1717d02e2f945c5f38b8be31716c62e2f805c5b00b8bfa1717e22e2f865c5e0cb8bfa971784c5713c835713f20df22e2be45c5f0b51b85aae2b85aae2f9a5c5d7cb8bcf9717c1105c6f384171f43105c7ed44171f8375717c5c5717c275716c275717c4c4813f2102be4205f0b52057]
set_option maxHeartbeats 0 in
theorem s11l6_27:s11L6 s11d6_27:=s11g6 (s11h 276 1806 [0x3df87be0f7a1c58d31ee0d18f780fde6df71eecee3dd07b90e2a1ee03db07b308f601cfc3d407a54be3db87ac0f481ed83d9065951ec438f5e1ea99fc7a717f11c7ae478e521ed431e987265f3723d59048f681e8cd18f661ec9efda71eb43d492c8e3d8bb168f601eb03d787ae7bc63d587ad083a068f581eacd18f541ea42d,0x802b86603787c067d7f96d47db7b8fa0e8fb41f643ec03f1f54ee3e687c574a71e3df87537b8fae8fc7d60faa1f303e59dce63dd9b1f8fa8376c7c40f86ebbb47d30fa41f44d8fa009b1ef0740d1f3c3e707cd0f9818f84498f7c1ee8d1f2cd1f083de87ca0f921f20d1f1c3e307c50f8818f84598f7268f861f08d18f821f00,0xf0415207bc0c7e1747f90fb21fe031fddee3fb07df0f0418fea1fd1ee3ef07f30fb01e183f90605107f10fe01fa0151876f0fde68c7ee0fd01f75da71f483e4876b0c7ed0fd01fb03f5ba04602a2347ea0c7e90fd096d7dc7dc17e8fa21f20043863f387e60fca1f903f187e20fc21f803ef87de0fba1f71ee3eb07d40f9c1f1,0x3fc87f30c7ee0fd21f883f007db04da1f683e987cf0f8e0164131e403fd87fa01461]) (by decide+kernel)
def s11d6_28:=s11s 40 [0xd84e8a2f8e09d2d84ea9397f77c274be13a47a5f0013a5f09dd05f8813a5f09d0c5b1013a5b1013a5fc013a5f09d2058de0827481bc27484a3e9c09d207d527205fddd205f09d0c40f413a1881f82743103d8809d207b09d2158fd80817c2775103f06e84e97c274b1cbe2e213a5f09d1e52fae0d12f867ae2f854ae2fae2c4f,0x4ea22fb409d2f84e942f84eca2f9c09d2fb609d2f84e8a2]
set_option maxHeartbeats 0 in
theorem s11l6_28:s11L6 s11d6_28:=s11g6 (s11h 144 1934 [0xfce403020b0fa402820a0f66016440581f11006ce406880a03d42038406806a10181ffc034071fe033080b1014018ddfc80910101f3f59cfe3d90807100c20149f1ec9d64057749cfd680ba6f41e3749ce9fe83a401749fe9008200dda720099fb4e400b9c900001a03ffb648ffc68ffa1f911ffb8ff81f8ceed8f94ebbc7e23,0x3b4e42aa72074422a720709c81b1034206440c08c5205cd1e8c32059da7205440a08f56952a9fb6f53b7be939d3902620044090dfa02e9b9c3c81134de3c81067e87901e8]) (by decide+kernel)
def s11d6_29:=s11s 40 [0xc817c30481746fc81785c4b13c9ec7ea3e3f17140571716c57171185f171145f171005f1711c5f1712058de409ecbea3e40be2e28081dc5c43103f021e5279c1e52b8f28c2f801e52f861e52f881e52f9a48fcc7c7e0880f29bce101e53a86203ca7ed440794fc2e23ca57349205f31f205f0f9205e0f9205f09d2c4f0413a4f,0x3102c73f06e96395d484813d244817d06]
set_option maxHeartbeats 0 in
theorem s11l6_29:s11L6 s11d6_29:=s11g6 (s11h 181 1394 [0xe340663471d106020dc41988360e3820d44178593106868b2c5fe419082e10666b7d20c82cb0dc83110606fbeb45932ff20bc417082c10441905620b4413881e3482c10561c7041308231040209041508290c828104a68c827104c2080d904a6f7d3719048208ddf5a411064108820103e2078d1c81d0db37e87902c6cb901e1,0xe4821443909e2130425884a109a190a02138d20a0429064288850763919a39b909e21284272dfb6f484d1098efad190962004d190941c84d2125d908e6c72f90922118421083b10902118d20e8d211c4230845346422084334842108221012f907e6907c97c83d107820ec41d071d107268c8000e3e180d420e00341a3fc71]) (by decide+kernel)
def s11d6_30:=s11s 40 [0xb86e8c2f86e8a2f800dd2f8e0dd2f9a38fc52c7f10374ae1ba18be20374be1ba40344ee19e1ba40ee1ba40b1bc106e903786e905477401ba40ee1ba4251d503c813c37503c81bf78437481bc81a397c52c817c37446c81f43774103bc40dd20770dd0c40fc1bba881f826c817cb1cb13ca16395c616397c016397d2447e8363f,0x31067b3f3b6902fb00902f99e902f020dd2786eaa2b86eca2]
set_option maxHeartbeats 0 in
theorem s11l6_30:s11L6 s11d6_30:=s11g6 (s11h 137 2131 [0x570994c7398ccdc4a69dbdf57d688f13189b4a6d5c091ed3b4f3a78da25c66d3eaa0a3163946e6db427708cd6d5856adfe5379ada9c42b62cc351c77fae5f68e5f5a4d66d68da7865ade45a60f204ad54e941e40e369a76a3b47169b6fca76a38b56b58e9aacbe20ea3b6988c66f39b4a48f69c0f608d3252fd5b7abefad]) (by decide+kernel)
def s11d6_31:=s11s 40 [0x1881ef406207e881881f831c817c534817e406207d7840baf0817de06207d0818bf30813c44c206f201ca5f093205f100881ac402206f2090ba208243e90485f106881f4410187b002081ec406207e1180be0b510376a2088fc835103f6a2050fcdb5103f6a2030fda880a3f00d440fc3b5103f099902f1df902f33e86207e,0x81881f8106206b041881bc310187b]
set_option maxHeartbeats 0 in
theorem s11l6_31:s11L6 s11d6_31:=s11g6 (s11h 215 1782 [0x2430e96683aa4ff4644b0895671e9cd08cc3a50063676f7bfe768e44a08930f4e0fc74504ac0f2248448b38e032806411081f683a188800fb21c890111e2238446888c0fb0222c44525f2224444006311044ff48880e841c887110cf71c88577fce440a3e3a0bdc88411064fc7c72208440888010fe4fc7c7216841508040d7,0x429144f7e9142017c39cbb22819fa0ec0bf83b0ee7227ddf72279d0958d1c89403ae09b83a401d70e44c089611282248137025810221d34322740349a59a9138691361c897112a019444981d6112209b412b86fc03ac1c89a0f50019044998458fd3f203c13687470df80f2268435083404881d199c1d574899079130225c122,0x1152cfe02f88a80e72201c396820447cb33076c451089f1126076c3ed889e1126c991421f6c3a723f92973b7bdced0b4c3914e22984258069056c0b183914a01a4d22904519a7]) (by decide+kernel)
def s11d6_32:=s11s 40 [0x7e0c4111f8310547a0c4151f9a06207a681881f9006207e0c404f4fc2761881f8310287e0c4251f0310947e381881f0e06207e6c1881f8310187a0c4061f8310147e001881e8006207e1c1881f90cc3103f06431207e0c70c40fc1880f39f85643103f0614d207e901881f2406207e7840bcf03103e3c0c40fc188563f040c5e,0xc402a4f41880549f83102c6e041881a8106207a041881b810620]
set_option maxHeartbeats 0 in
theorem s11l6_32:s11L6 s11d6_32:=s11g6 (s11h 405 91 [0xbd00c00fc8aa119e23383919a233010293e0ab88cb1194e9192232046388c6118a231046188be748bd37f202039708c21182081439c88c077f22fc45f08bd040a05c80b708bc1176081410208ba0e45c88b803b2017d5fc8b7116c22d445a08b3116422c445808af07e931cb43d722b845688ac1156e915408100b706ed09701,0xe444301840fb8cf23e003188cc27c75407e385d0ae391ee23d95c8f511e823cc47908f111e01c8ef11dc22b845688ed0e45308ec11d623a847488ac11d0239c47308e51156239047188e211c2238046f88de11ba237046d88da11b2236046b88d611a6f722f402f88090e5e1c8bb1150235446a08d311a4234446807efe45d88,0x239c48a882b10141cc80f5073a1226243848081ea031c0f1c48a09131224244441009100770243c48708d4117ece3ee88b077f23e4382fe2434486090b121423e446687dd07244f82f424243aa837612101c907120cefe44283f241448209031204240447c8063120023fc46988be030e23f847eba3ee08af0e47e08fb11f423,0x49a892211e42374462085f0fbe22c849a0724cc49907df097e23a84988930125e24b846e08c3125a1f784588724b0495888e0fbc12f84950917125224a04720927097aae3924c249443d892457248c491041512421c920123e2478478885e10161ccc0f8873b123a1c90f120407c41f9091c0e48d891a1094246448c0917122c,0x5284a4894811e623a03928e238046a88bc118e230037b8860105825184a28944128622f03f107b6116a22a437b89421282237c4630725003f088b4127024a839214242447d08f8127e24f846f020a119c231440287e20fc01ed83ab072a0dee24f449e020a0fc01304459873c0e49d893a0fc223d449cab9270130049b8724d8,0x47108c90fc822dc032894d0e4a607e45701903926424ac48f0918121623ec470820b119e232040307e30eae1cac10587e367916c1cf403280640e491891412962]) (by decide+kernel)
def s11d6_33:=s11s 40 [0x7e1cb205f1cb185f044051bce10147d203051f6910279820573040be98815c010a06f3c409e00f103790b05f9c40be0081637800440de0084a3e9c0040fa0080c3e800840fc014103f001ed2f8f6902f821c40de707103e801c40fa40294bfa08143bf8204f201165f091205f2013e5d2013e5f8840a1dc3100d13f06786207e,0x14e40be405b4be406563f101889a]
set_option maxHeartbeats 0 in
theorem s11l6_33:s11L6 s11d6_33:=s11g6 (s11h 192 2382 [0x8396198ff48151f587d70c878c470fae1906d4b92cb6a38816ccb7b2f8ff18816cccaab9f0cae4abefe335b165451cbff7fceb6acaaa1e2dec73d89ed994fb7a0a4af4cdaaf4ac7ed9bd419f3cca318fede95e8da2532b541dd1cca79aadaaf5283ba5b965651c0693782511cad539956e5eda2cfa7eb2aa83b807702daeb5d7,0x406a2aaa90aa40a38ff071813079c4a28724ed90a6fa87224fd491cbfb41475594fd872468f6bca94af4a84d26ddac7f2f94dbc53615ea539d4c7b13dbd6ad119d893617de315255ea50b54d147d5a31ad2a42bd2ad29d790f18f6270483cc5c95ea5079839cecca4d6f59594701a90e2]) (by decide+kernel)
def s11d6_34:=s11s 40 [0xfcd75017cd74817c80de97c6ec817c8140d13b8679028772050b1bc110286f205151dd01028770ad204f0ad2050de1a640a1bfe102fba205f2128b1b42e4813c2fc817c324817ce102c6d388081d489c8174e102c6f21c0be1fe40be710103b913902f826c40de71b103a900a12fe2205f2030b1bc110186f203251f4e10187d,0x6c205f0e1205f30b1fa030b2f9ae8]
set_option maxHeartbeats 0 in
theorem s11l6_34:s11L6 s11d6_34:=s11g6 (s11h 170 490 [0x8d884a10f0b7edbd213448d33f5a4b3091833e307b92f92cc259448b8964341ed12c867c9153480e0df2298c1ee33e40d077b0d80520e0aa4819347f8ef468ef807b4a65b2f94da4fa922820883258c489881e3464b18912364219a4103be9b8c8241222cfd6921618416e92141fb8105234921e21dc0f8b3921c632c0292c41,0x428672392da69ff192d823904459be854e6b08a4b5896a37a3070ff924e2228d1fe6e4933b190f60fe90fa2495d6cbedb65f1cbe4b4892312d02488d692ce24840f907f20f0207c838c724803c01a390c4247cd20703bf891e0c71923821e5d8efc68e6e4]) (by decide+kernel)
def s11d6_35:=s11s 40 [0xb12088de21a4111bfa102ef42088fae08175c102fb82088fa65e4111f825c817825c817c25c8223f2108fd085117cba47e5d240be5d288be41516379044a8ee19a40beede3f3b31f9d9902f8449027b42058de43917c70481792547e92a40bfbc63f4040b1bc120206f688081dd01044772010a5d4040214fbb08177620207d,0x2088b1bc110446f0b1204f]
set_option maxHeartbeats 0 in
theorem s11l6_35:s11L6 s11d6_35:=s11g6 (s11h 197 532 [0x92f625f44be09760e49a064751beb497b126208604bd1bd24cc384301c9301258085c3fa8785042e25e03925625dc320743c20979125e08584bc0708583fa0783042c25dc4ba892d042c1f6d25984b888470c96b12e425c049507f312d825a84bb097512e825cc325c8494888d7616d9a3fc97112e024a0446096f12dc0c502d,0xb78d266036a9498f130a265c4cb097d12e824d4447899513281fdc3c4899313240d2810c821a0d7c0865aa4991132025d0d26384c207263c4c71ab526344c607262c4c5021a13121fd83c4074004342620dbfe4c38986130a26103260cdf61431a4c106d62930226004be09730c86bfed52843425fc4bf09733493237d8f0e1,0x9970e4c6864c089380ff21c2c4bc8999132c26304c189800e49b821c0ff01e2c10e0726604c88987130425fc4c8072618325f83266449b08900f14]) (by decide+kernel)
def s11d6_36:=s11s 40 [0x6650be266d8be26630ba26630be26628be26638ba26638be65240be6c640be50e40bfbd240be40494be33e40be4051cba21640ba21640bfbce3f8371fc1b902f8d7902f964902f6f28fd81c7ec0e40be0886e368221b8df9811036e60440de0874c9e0880e99bc824113c8241103790dc5dcc40bb98817c74c7e4123f209205f,0x4cf7acbe26758be2]
set_option maxHeartbeats 0 in
theorem s11l6_36:s11L6 s11d6_36:=s11g6 (s11h 154 2368 [0x4a844808912fd393526cbe4d41a552534111070888a52b6aa11113b53929808883252cf3266c10f89a7134826984d2094a043e26704d2899d1348e929289933e08784d20948043c268c3268c31326884d0a3f01644cd09a0133e126684cf099d47e02cbb2669d26702f3266c24cd06f3eda2f3e843a10875d1cb96fad6f5e63d,0x9fb4fe726c9d26c03936226bc62287a76935eecc45cfd26c034f6935ef71c9ae27f7ecc558f1b7bf731563c76935a1c9ac12a26da65193561c9aa12a06b4aad3a8c94f350ad97c94e290ad]) (by decide+kernel)
def s11d6_37:=s11s 40 [0xf0c517c01e197c71e197c2447e50680aeef23fdf11f941942b9418c2f9418a2f941802f9418e2f820c4b04189e19117c3142fb60c5f0c30b618517c0062d800c5f0c70c5f9018bef0317c4062f0223d2791ea22fa023d2f91e942f91e8c2e91e8c2f8e23d2eef791e97c011e97c109993c4cd117d009997c4cd80c9e267bda5f,0xf0c617c]
set_option maxHeartbeats 0 in
theorem s11l6_37:s11L6 s11d6_37:=s11g6 (s11h 140 2481 [0x19006505772be9c9cc056c272c4e509c900c66e7e9390271c1ff4dc9c65bf6812f7f2715eede937ee9388eebf937ef757c9c337f27081ff7d2705dafe02f9a393800fc06f137e1d3cb8c9be3598526f4d26f12ff5bd6cbe39376ced1cbebc9ba25aa96a88ca1c3e9137226e04db89b6067026d44da13cb93661d2e54b965f1,0x27704ed8df27604ea9a19c09d913b467c9d90da6f2760d67c9d727275834f2754393a8274dd2e393a427444e789d00c9cf139c273403289c3138227004e409c4138]) (by decide+kernel)
def s11d6_38:=s11s 40 [0xdf50ab97f50a5c7e0d71f86b8a2f803da8dfaac17e76a2f8005a8de0350a3dea085e01a821f87ac7e007acbe3b5223d801da8f20076a3dea0a52fc2d45e113351b846a0e53f08093d47e100b51b846a447a11a911f8420d47a11a8a1f8436d47e11a921f846a5c7e602351f8d6a2f0835a8fc2350a3f0011a8fc2863e102865e,0x31a8ae63517cc6a14774da851]
set_option maxHeartbeats 0 in
theorem s11l6_38:s11L6 s11d6_38:=s11g6 (s11h 217 2525 [0x28f68a5915b76fdfbcf19f47b498b7b9ef3119429d70a443eb0ff6d0c9906475fbcbd8c8b478991949296534abe2134d23c60b732925e53cca918c16e69e5deb77f6564714e138b966696466652475c4c9ca398f77190d51c8f447f714332f15ac66b3f78ed406f47cbc63a53923331c7dc47f715acda4ad6b58e2b5ad6b5ac7,0x5b596996df6c72cb7f4fbc7df626bc8dbe53f7d4ddffbce773b7d6eeb89dc8ab6456bb93dbbdbb7db93daa966d4e7eed1775d99ec7dc749bcebc8eb953265dc26965275e4e75a44a7737d32a6bfdf90bedee3d0161d5acca6b4]) (by decide+kernel)
def s11d6_39:=s11s 40 [0x307297c24c317c4020c6b100831bc3242f9a0c5f101861ec0080c7b11a031fa2080c7e1018e5f1029a5f1120be21e17fa6a2fb8d45f1fd1f8fea22fea0852fecd45f0e1d45e41a8a1ddd6a2f84dea2f04dea287e6131fb09942fb6d450ef8b517d4a47ea52d8be14fa8bf83517816a146fd48851ed06a147bd43051ee96a146f,0x4c0c4f113031bc]
set_option maxHeartbeats 0 in
theorem s11l6_39:s11L6 s11d6_39:=s11g6 (s11h 152 2593 [0xf48a4032cb062ec9cf3ba5dfd946023251fb64b4e49e965d4ecbbd985e136fb34ad28f851e999597251e0338689e329ca39334a51d8a3a1f928e5367de51a87f7a1928e16659f28dc8642b674928d8cfb3e51a99f28cc01f8a345b9d7e51999c528cc5193ac9462bb2517bb25a8946092d4674c96a2cd2f396891928ac394521,0x149e6454a4a148a1d5f1ca51494a14f8a50324a1138a4904c6291194a8e5288a4e1490290c5280a4d47cfcad29089fb291c520a3fa5278a4e149af71ca4c14961ca4b0ca4a14922920d291c5233dfa1128a451488f7e94862908520825632abb65a1]) (by decide+kernel)
def s11d6_40:=s11s 40 [0xc40020f62030409b844c0c6e1018394fc20306d9f85844063f080930c7e10182a4f42031637080418d4201063d080418dc203223f080ca8f4d04063d341018fc203143f080d28fc704063f086c18fc203243f080cb8fcc04063f1a0c5e106831f8406187a101851f80080c7a002031f84063863f0ac880c7e112031f843c0c7e,0x20244be2027cbe20304bf104143bc4485f8868bf1040c3d]
set_option maxHeartbeats 0 in
theorem s11l6_40:s11L6 s11d6_40:=s11g6 (s11h 220 2642 [0xb253f22131eb253f2a65c48f63a799d64a7e56b1d756a9a92094471209565e4715a715ac84acece701bc2bae95bd8ebccd42560fd87e211302257456b5ace6d32b2424e603d83fab963cc49c91c5755ae4fb1da9e8e51ce2552adbd8eb0fca65e322b5d08a03607ec68355afa1f8e2bef0cf4475f6b0fc72515a21f8e49a8f7d,0x6f8ecf8c4fe64e477f8c202f25647132722bfdab5a4ea621e2b58c2018ad73316878ad7d5af667a56cb991cdb54e39b6a7e574ba949f638f3e573a4e7931eb554526caa7f9d6ca8e5f48eb35d563e4cac979acd4d49d9412a656ee5e4c091e]) (by decide+kernel)
def s11d6_41:=s11s 40 [0x4717c24c717c40e0a93d881c58de2010e35880438f62010e37881ca8f6d040e3d8e485f002071f40081c7b1014a5f1042a5f2f71f882f72f8e2f72f88185b1030be2070c3d88145f103851f44049e83b88d050efa1217cd682f88d030f6004683df8104f101ca5f0e11f880e12fc40932bc41012677101165b101165f101225b,0x113071bc707297c706d97c58]
set_option maxHeartbeats 0 in
theorem s11l6_41:s11L6 s11d6_41:=s11g6 (s11h 161 2744 [0x931239d93f3f4a84ca1887cbcf4939353b31e9ae3c5261bb93f621f1e995911ada2b58e2b5878dcc6ddbefb9c3d7de7179878b7b8f1e8cc3d7dc78c69e21bb9a3efd0894358cca6b0931472884c228045408e4d5aee7d3b5942c71393327a55fe52d8c203fed6c749b4c42636aa929df2ef3b22b77ec91f6c9bef3b4d4849891,0xda686524bcfb189693323ed6d149c7b446630fb987ad72f6985d45ecc8c97]) (by decide+kernel)
def s11d6_42:=s11s 40 [0x9e00f083788b05f9c20be0040409bc04c27801130de00394be0036cbe2c200be0024cbe0040549ec0082c6b0020b1bc008046b002011ec008046f002111ec008547b680041ec008407b0090ba004243e80485f0068ba0041a3e80345f002061e4008187d002061ec008147b1010bc004043f08085f002141f840e08137cc1c4f,0x1800107b002141e8008a06f3c20]
set_option maxHeartbeats 0 in
theorem s11l6_42:s11L6 s11d6_42:=s11g6 (s11h 412 614 [0x2672c7058d8658d0b1916302c5c58b3ad2c559e58a0b13572c485888b10161e2c385868b0c16162c285848b08160e2c1825684b804d22c145820b0316042c0425c026957fe8e922c0057fb3cafe097009a4f0a95fa2bf057d8afa15f2e937e2be057b84aa15ecafede95eaf7e95e82bcc5790af110926fc1e5750add15b44f1,0xd67edbd2cfc59f0b3d16782cec59d0b390cb38166e2cd859a8b3416662cc85988b30163a76d7b6960a2be857b19c95e429645268b2f13ea0f965c2cb4d6725960b2b07c32415922c1052c8a5f1654196522c743b5bad2c0d1e52f0b28164e2c9859287e83c0a57c8af177dce5920b2316444e5908b20163e0f2c78d1fa058e8b,0x858afc15eef995e829684e23a59b8b0a47e9f95902d55d2d1859b0b20161229684fb0b3516a8e96a62d485a8a4458b94b3416102d40af969e8ad4b4e16662d35d2c1c5a60b3216962d285a48b48168e2d1858c837715f612a88e4af3149c2d15dce8e4adc0d042d105a1914a392d085a08b0614c077d4ac90796802c6456e04a,0x5ad0b43165a2c945890a6116222fd2dac5b524452da45b08b1016d0ef4babeffdbd52d805b38b66161e2d95d2c3859d8b0d16b4e96c82d8c5b10b6116c02c841e5a10b3a1658195fa296c5af8b5e16bae8fa5a38b3916422b8058607296c5ae0b5b16b42d645ac07e904daf9bbca5ab8b5674b2015942d043f48b3816562ca45,0xbbba32d2c59f8b28160029945bb0b5a77a5a007ea064a2ca858f0b1b16ea2b7853207ea064a2e58dba5ad0b4a167c2c9c57f8a6316e22da45ac8b49167a1f7f96e82dcc5b817f96b02d3c5a40b3c0cb44165c2c9858a0a6216e42e5ad3a5b88dcb7016de2db858d13fa5cb1a15ba2c4c57f0af874caf5149e2db41373a65b63a,0x5c10b8137a5a28b8016022dfc5bf0b7d16f81fac578b396f61fac5bd0b7916f02c045]) (by decide+kernel)
def s11d6_43:=s11s 40 [0xd80103c27b002281acf0825803c20d600f083d801160f60047a3d84180107b013841ec0083313d80101026b002261ac008987b0020394f600406d9ec5840083d80101267b0022f1ec00813d3d80102767b0020a1ec008947b380041ec0086c7b002121e4008487b002171ec01a2c801068f200d16c008347b002021e8008087b,0x81c5f1030a28fc21f17843e2f887c28fc0040689ec33c0083]
set_option maxHeartbeats 0 in
theorem s11l6_43:s11L6 s11d6_43:=s11g6 (s11h 344 2223 [0xcba934ba8174e2e985d28ba40cba317442e845d00b9f173c2e74d0f9700022c5ce0b9b168a2e505c30b7914be29345cd065cc8b98163a5014b97170a2de01f08acd08b05cb065ca8b9434b80172629785c90b9117202e3c5c70b8d17182e2c5c50c3502280448b8915f22c085c40c352e1c5c30b8574c3526fc132e105c185bd,0xb2f171201b04dfba368797322f35d2f305e59a5e50bc974bc8178e2f185cc1a5e28bc417862f085e08bbc17802e205bd8a60149ce959202305978b94177e2ef05ca33b4bbe0cbbd177869a6a5ddba5dd0bb9165e2c545dc0bb7176c2ed45da0bb317642ec45d80baf0cbae175a2eb05d58baa3be5608a9c170e2e0c5c00b7a07,0x45f00bc7169c2ec05efba5c60bde011c2ebc5be8ba616da1cbdd17b82d885ea8bd3164c0f2f085d28ba40cb8b14c42f6c5ed0b6d74bbd179e2f645e73a5928acc17822ef45d18ba1172a2e285be0a61149ee97442e805ec3a5eb8bd616a22f545cfba5ea0a9e15662f4c5e90bd1173c2d345e83a5ce8bcf34bce1780022c5648,0x2fb8d2c545dc0bed17d82fac5f50be917d02edc5db0b9216ea196c6e97ce2f885f00b280797882ed45d4065c88a6516ea2f99d1cbbf177c2e045cb0a6417ca2f78612977c2e040483a5e70b27163c2f0c61297682e9c5cd0b90171c2e105c08b7f14c62719d2ecc5c78be5011e2ec85bf0be417962d49d2f8c5f10bb1171a2f8,0x3ecaea673010601873008d08946008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd858a9bd84baf7772fd45fa0bf31eebdf72fc85f88bf017de]) (by decide+kernel)
def s11d6_44:=s11s 40 [0x14e5f102da5f10f1f8810f2f8878c2f88141026f98289e2260a378a0e52f8a0db2f8b08a2f8498a2f880a9147b1028b1bc402146b100851ec402146f102951eda08147b4828ba2120a3ea4145f3428ba20d0a3e881828fa2060a3d88a44f114851bc21c40a378830571060be20c0a3ba610574c2051dc40ab97c0082d80105f,0x341030f62100c3d9a185f1]
set_option maxHeartbeats 0 in
theorem s11l6_44:s11L6 s11d6_44:=s11g6 (s11h 367 2495 [0x7cd307858b8a67138e299c4fc3de60e8c1c1836dfe60d0c1918302dd060b8c160cc151828304c6090c11674a1b41a58b8c0217ded7cc10181e30381ac9a6068b1614cc2998330306058c0a18122b1cd0d6458b0bee1810301c6031a3958e5fe5a78c0516ea2db4564b3968a02305979a580827d2ede96b40c900438ac904ac1,0xc0e05d219870eca6813f2308060b008c010e81d5a330dc61b037714d0307cd08cc5978bf72730d45648adf0cc3418640f3078606b3b4bf615b61cc3306e4698642c609e5640c311824686e4772c605f88c30159030bcd30446049dfa5f80c2e185ab7985830ac6151b30a46140c27184c309460c8c2418463088610836818403,0x430506058c07672a136825706f02d7c6220c4315d42b18602026d17fa2fd05f9066133a5fe1dcc3f18702b185348c2547e9f96b42d705fd802218322fe86210b4c1882f757cb7418302fe46200c3f186230bc6118c17182630286030324163209105f98c3e187a30f061d8c3a34c220488090c5a28bf818722c64d30cc1e6108,0x8c3c0cc2e182077e98024f2b20398a0d798682c686168c1d182a30306040c4f27989c2e58d026e17ea1959030ec61b8c2c04dc09606268b6d180031189e331300110c1c34c4b0d3cc4a189257c5aa34c1b188af7698902b20330a45ffba620066140c0f3bf4bfe188e2b205aa8c46188a7730e861c8378186c29a44e40c27183,0x3cc62007431859cc6018be315433178d2c759ca6b010e317462e0c5b18b42b48df662c87316056aa5e62b8c5618aa2b2c61a8b24163e2c716ed95966f71e62a25e6298b236729a86290c511644ce58f]) (by decide+kernel)
def s11d6_45:=s11s 40 [0x28f67040c3d886c30f62120c3d8818b8f6c040c3d9a185b106861ec42288c3d881889e7b1014e30f62061349ec3ec40c3d88182da7b1021e5b10f185b1021e30f6206563d88c030f62060409be60c27889830de30394be3036cbe2c230be12630be2060549ec40c2c6b1030b1bc402186b100861ec402186f103111ec40c547b,0x103036cf62c22061ec40498c3d8813d187b1027630f620a0c3d8819]
set_option maxHeartbeats 0 in
theorem s11l6_45:s11L6 s11d6_45:=s11g6 (s11h 184 2770 [0xc0b2318ee31d81e63a8c74045e2454c73164c4f2fee261e61a1a662e8bc80a1f132c9462a3b4e6390c6c18b8ce62d1398d631c46380c6f6731b8636a269cc6c18d61f72f3149d2c8463503cb21772f31a5130fb914c5e18d0319dd98b631646298c510e5ad0b2004c69054c6607879640315c5750c5618ca0f31905711398c61,0xb0c9519280f324c5e28c92192269792698fa2d1433240dbd54c8f07991c32345fb0b93079918699122c0863e0c8b045c08bc0461a58ea3f38cc8a34c896792cbc1e6440c87190c319863d8c8518c60f3210641b398f432081e6408c5f4bcc8018fe31f863e8c7c6779e898f6845e31ec63d0b2416382c891f9cc7718e631e463,0x193e0f327864e8c9c1936318464d0c99193031f83e9916325c1e64]) (by decide+kernel)
def s11d6_46:=s11s 40 [0xa3312f9a0812788341026f98689f30d17c44c346f341ca5f341b65f161345f093345f10682a4f620d1637880468d62011a3d880468de20d2a3db41068f620d143e886c68fac0d175808347d6068be20d7cbe21864be21217cd242f88bc68f620d2e3e88181a27b0cf1030f62061989ec40c08135889830d62260c3d88181ca7b,0x6c68ba68d7cbef0e68be20d17e11a2f9]
set_option maxHeartbeats 0 in
theorem s11l6_46:s11L6 s11d6_46:=s11g6 (s11h 280 3232 [0xdcac99b5456b2f231f342ad6b105931ac4d635b561dd25e55ad6b5ac2370adac9596e545c750fada211903e21219b551ad74a6ea3d6cd56b1c5dc515bb8a1eb091012196756e7145d738488684661ada2bcae701ec3584881f002119874a15cab5baaa9e5e53498d3cbd44f57b575543c3c8c979432a653455f143d14887bc91,0x47cd316426e489a0d6f65225811a82663454d5978ea71e59ca9cb066235a096e6a7a88d1cb565654d56f2d17323190545aa5aad271e465a2a4a9d99bd46630f19e96e943e7055ae5fb3252da5dc9b94f2aa56b2584b39692384da73335ace8b482912a08d037e02650cd4887cd6b2f1f046a4a956d144c342aafaacd8b39adcc,0xc40a22e885bf15a2a428170118144681445215a329909684667197380de18a96a117a3daa728cc3c4d4a9cae2ab66e9e85597814618db4a9ea1f42a8ecc60518d4a195e692e554d570d55b5752fe]) (by decide+kernel)
def s11d6_47:=s11s 40 [0x4f601d620de2075cbe32a20bec0cc4bec02049ec040409bd84c27b0985f602261bd807297d806d97c585817d804997d8080a93db01058dec040235b01008f6c040237b010a8f6d18083db010c8f6c04243eb05c5f602021f8d06897c33cd17cd05497cd162782344f0468be69117cd2a2fb4345f4068be68a174d142f9c345f,0x21f2e3f30103de6f0eb1]
set_option maxHeartbeats 0 in
theorem s11l6_47:s11L6 s11d6_47:=s11g6 (s11h 333 2033 [0x662f00a00f1fb0929d45398a5019ca27fd26423b04d02cdcd34452f29d06880b3513fc343c32cf4d34391e6768d03166829c86869a057066860d0b34b331a1433a11e5388d091a042cc8d34204fe8d071a0c34146820d031a04322c05c8ac2154c29c04fe0d011a006967a33fc67f0cfd047233f06458b9919f618cc0a217301,0xa50330dd2c1cee6938d261a4a0909baa998434586923a6918d22048834841210b06046619a40347c12233953479d347468e02331a36346868c8d18672a68b8d16160cd0d4cbe74d07177069a2a34185db9a68a0b3b14ee028c1f1e67a0d0516742ce4d9bf653b25e051866880d090cd0419f4317861c0b38166c2ca46898d123,0x5890260162234f1d34ed88a804434e85880d3974d382bebfcd3762ea69b0b0f1a6a097dd2c386648b0d04aeebbe58a6640b0c1a6834cc12b8d321a62347c1368d301a5e34b9d34846568d211a3e331c65d8cb81616345c57b8a78053eebb998c2c291f84b634b5dcb54cc5161229e00110d2c19882c206958d2a2be1380d291,0x26b197232305c10d20742581a4e095d94a999834686a10d3a1a64ca94ccb0fbfc27416e6350469b97f9a6234a413832b533295c25874d4661aa6ed9a5834a06931dcd2307e79a3235146a213febb9a4632f458a0d4304b0095c6a10d411a8034fc69f0d2504b8ea7e6910cae1626346057c071d709b869eba13082571a4432f,0xcd4e1a9a35301fb4d4b1a9435246a40d4717ee77ca14ccd1a360961d095c3e5ea690]) (by decide+kernel)
def s11d6_48:=s11s 40 [0xa3db41090f620a243e886c90fa20f2cbe2127cbe662b8beb82049e2170409be62e27cc5c5f113171bc395717d706d97c585717c24d717c4054ae3d885c58de2012e358804b8f62012e37885ca8f6d042e3da45c5d109171f522e2f8988827898885c6f20d10b8df90415f2082fe410b8ee16a20ae16a2171dc424e97c4465c7b,0x2121637880490d6201243d880490de2122]
set_option maxHeartbeats 0 in
theorem s11l6_48:s11L6 s11d6_48:=s11g6 (s11h 375 3399 [0xd671ade35b86b68d6c2c91ef851ab4bb563d6cf51f4167ae8ebef35ac6b50d696ff35a06b38d6610ce35943de866b20d631ac468f9c35846b01649aa028d44d5f1abc35746ae164b4bb563d6cf5b3d466ad8d5a1ab268f8c35601361649a9e16cd571aac3554d1c26c2ff20b8a128cd541aa63548d1c486a8ba6a80d4f0e941,0x8d867b8fbc57c8671acc54d4d851b0835f06bd8d6e1aca35886ac8d550e8c3548aca8914a6c18d821b0236006bf9a6b682430e9654d491535f8c7ab4d7d079ad835704a28e6be96cb4bc564146137026d1af868fac35843ad935442309b81368d7b347d41ac03561d135e86bc8d781aee35d86b50d75366ba0d731ae435c46b8,0xd930fec00886b50c48cd920fcc3644d1fd0afeff35a46c6bdca48fc809b4335d0a72f4d850c7e31ae63575d53d4d9004da363c6c70d8d3b9afe35f8ba4a651f896928fb635c86b40d631ab4355812b9749b18362c6c534494caa82ab2a231f846b8baa82bb9b081f043f02d1535c09f8e8e3624a8a8fbe00886b3952536206c3,0xa4098e368c6d100a21b4236806cf8d551b3c3674d36706cd8d9a13eb3e29b3236603938b3ca84dc69b2e1ff06bd1ded15776cd5f75de3fe98cd810ed1535e46af3aa6a84dc09b446471f97cac8ada4ba5a9af035ac6b20d5b1aae999b2c36543a40d545b92995595135ddd184da360052ada2a6bb025854c74d29aa6c70d940c,0x1b0a13150628c3cdb3142a1e6d28d9f1afe35f8b64a2536c86d8ad05bf54897048a36686cc34c944a384ae5b213188911b600f0f361026211458356d05028d322d08a6d78da41b5c36b46d60dab1b54ce6d48da81b4e36986d28d]) (by decide+kernel)
def s11d6_49:=s11s 40 [0x884363d880f92fa40d12f867a42fa40a92fa42c4f04909e09217d2222fa4545f6890be81217c4f5217c4ed217ca242e94485f4928be71217db242eb6485fdf5485f49be65f3cb485f48f225f61d485f4893e5f4958bf81217d219897d204093c42408137cc484f9890be2262437a40e52fa40db2f8b0a42f849a42f88481527b,0xc420bf]
set_option maxHeartbeats 0 in
theorem s11l6_49:s11L6 s11d6_49:=s11g6 (s11h 233 3245 [0x3cdc36736d1d9b840f37046e0023f4d6a1218247779c26336bc6d58da91b42e52b529b8fa69184c3079b02348c7628c3c4261e2618da81b4036fc6df394ad4a44c02461b383664384b034884490dbd1b780f0f099b00348876299e67854dbb07898e35546748da71b3636e86dc8caf079b7036dc6db0cee6736986da8db40e7,0xbcc37946f20de367376c6f10de174de01bbe37786ee8ddc1bb67ad602537686ec83ba1b943760b2a9bae37581260dd51b9237182638db71ba437286ea03cdc31ba637486e883c3ba077210586e80dcf082c37285429b9c20d06e68dcc1b9637281f883c3cdbc1b92131c1dd0dc81b9036e41e6e38db7077437186e29b37146e2,0x39bfa5fe6fe0dfb1b9c33e06fd22f51bb8a3aff37e46fc0dcd19ee37806fb8df61bea37d06ef8df31be4130c9e5e6f58de61bbc3741ba567537efa26284c307879bba373dbe7acad0ae6a9be237c12ea8cc89a049c6dcd51a303a7e26205721bde37b81e6f683d6552a1739bd837ac6ee0dea1bd237a034803cde71]) (by decide+kernel)
def s11d6_50:=s11s 40 [0xb5882f880bf2d880bf2f880c92d880c92f886c5f1037e5e3820204de50a3f1050a5f3c51f883c52f9c0932b9c10126773820b1bc4702f880ff2f9c1080ee21b0409be636278898d8de21b16378804d8d620136379c10d8ee20a17c43628772cb1f882cb2fb62cb2f8bb8fc5dc417c5ddb17c405096c405097c4360a13de2105b,0x8523f108525f36b1f9]
set_option maxHeartbeats 0 in
theorem s11l6_50:s11L6 s11d6_50:=s11g6 (s11h 214 2506 [0x64dfe56a8b741c3e38786e51a70b8e041c3a387070b8e1b379fa2cb0e1a1c3238605690e1707745fe70b0e153670a0e131c240b206cf33f4e111c20164c39c1e38387068df91b3c333c6fd03ba195e38307059b38107051bd9c1238219fa7038e061c0a19c082d3c7018dce025b9c023800de7e9b3a33e46671a6ff8dfe14fe1,0x69c50389c7128a820e7108e2334c91178c2a047130a811c4469c4a389071180331c441ce21273684338687078e0c1c02387c70f8c081bfa36806688e191aae38386588e0b1c0037403387470a0e071bf8d7e70f0d9f19a0387870c0d561c1a32c054035f9b9e33e870e0e131c0c301c6fd8ad41500388070d8e0a082c0288399,0x38f471e0e3b67e9c741ce391c70cfd38dc39c6c38b471a8e341b9c66b76e7ea738c839c6238c0dcfd2a107178df8e7170e2d15080ee8d32bcbfcad2169e38b07158e2a34c931790389c7130e2419242f1c5410e291c4a]) (by decide+kernel)
def s11d6_51:=s11s 40 [0xd8dd882f88281a2770cf1050ee20a0409be61427889850de5036cae20a06d9dc4049943b882858de2011435880450de20a2a398828a8ee210143b880ad27880ad286f0d31050de3be3f103be5f1df285f1151f88a882f88a942f88f85b11f0be23e143d88745b10e8be21d143d8809b2f88941026f1128b1bc41494770b9104f,0x67f1fb3f882f881bd2d881bd2f8dd882]
set_option maxHeartbeats 0 in
theorem s11l6_51:s11L6 s11d6_51:=s11g6 (s11h 291 3018 [0x739606ec0e571cacad272a8e541ca639487288e501c9230906d10dd308143348a2abfca7278e4e1c9a39303a06bbfce4b1c9439246eb8cff1c905154dd61c8e39187aa9baa33f1bfce451c880ad871d0e361c6a38c471607390c71e0e381c6438b87158739086e91a71f0e3b1c6638a87100e411c8038fc71f0dd107da699281,0x473c0dd91a0039bc7308e561c8c39dc73b0c9609cea39d0db507546d544571942771ce639c8738873d9544502887380e6f6ff39b87368e651aea39b07358e6a0ba439a46699a64a84e68056a5115c651c26c1cce39987328e641cc639146d18cd31c9051140a21cc439846590e601cbe370c2070e5e1cba397072d9b396872c8,0xd143a046ef0d051cee39b072d0e4b0e7448e8833e70f0da519aa5114e1e1ce234c87318d981d0e3a1873f19f3774682144539d87358e59749392862c8e851d08369066a145539e07418e821d023770681945539247400e7f1cfc376c6811c754194e7d1cf83751eda882233ec64b84dda1a0239c07310e571c8e1ce7b1cf439e,0x6f9fbd6f61f9fa1fdcbcdf3f5bd3780683873a4c7490ddf1a0c1ce8c1d0836a466c8e731cce398072a873a4473f8e1f1c3e3a40747ae49c9a3a2c6d40cd81ce435087330d991d1c397c72a0e8a1cf4c927261a7468e8c1b4e335c69d0e651ca63a2c7440da619ac39901360e521]) (by decide+kernel)
def s11d6_52:=s11s 40 [0xe63f104e65f1080be2048cbe20334be1122096d040409ada080933988e45b089104f6820204ded024caed040499dda082c6b6820b1bc4722f880ed2f881c12f08401026f98809e2262037884058de2012035880480ded04203b88445f108111dc404297f6082fc1d8fc441d97d9747ecba20be20a34be20b34bf0723f110725f,0x85458d621516378844a8ee4]
set_option maxHeartbeats 0 in
theorem s11l6_52:s11L6 s11d6_52:=s11g6 (s11h 170 3167 [0x3a8a7518e9f1bcc132ceba9d4457ce9b1d381dd753a841fcea01d3e3794685913575563f7f9dab9c66f217fb73a24a74f0e9d1d381fd0674051354e73f8e981d2a3a6c6f9d3239f83f98d093cce971d286314e991be74d8e9a0f0aa9d326ce981d2e37882cc2b7a74b1b3a54d3a51d37846840472f187bb8c718c3c6387f43c7,0x3a046f584ce766f9d540089d9be7560e9a1be7560e801bd03aacd432bfa9bee928cdea0d206b22bdb7e7550de8340ae758e537a468685d251cdac1b0c34a866e1d353aa07530dab1a507514ea92be7540ea71d4a7554ea61d4a36a866d9d658fceaf9bce1fd42660d0c0a0944557e57494e9e3a6a752073a807518e9d]) (by decide+kernel)
def s11d6_53:=s11s 40 [0x358805b8d79840235e6105b041ca4f1008394de126089e2024c11bc402dc6fcc2011bc46e2fe6105f1088204df31113c44c446f441b657108836cee2024d11dc4222c6f100911ac402446f101624f1016288de21a2111bc445117c4742f88705f1065e88fc2025cbc2025cbe2025d11f842a08135882732d880cd2d88541026f,0x1f117881f12788044b10089e2010729ac404982]
set_option maxHeartbeats 0 in
theorem s11l6_53:s11L6 s11d6_53:=s11g6 (s11h 252 2704 [0x23ae86038eb41d643a64ef13a847598737b54ca89a2343c6328b543bceb11d7e77abe75815f6cebe1d7a13405a99b9cebc1d766ceba47e7a6944cf16a477c693ae475c0eb71d6c3ad475a0eb3536a6768c6416a22ae87590eb11d603a106d78d2c2737ceae004437ce831b10337c6d68eaf09d5c3ab46d68cdd1b5c337829cdf,0xc3b346228ae81d8237c5dcdf11a2631a057384ecc47e9f95902d6839d968fd3f2b205ad07e9be034486338ae609bde69d9477e9d926f4dee1a22319857284ec43bceb90e7640ec71d7c2dc475e0c081d863b1875c0ec21d7e2da475d8ec51d883adc7618ec1110a75b0ec23bd5f3ad47609df4ca9a20099d323a887600ebd16b,0xc4732b4136825719ca35d47130d1fa7e0518aca15902d685750d753b68ef363867202676d0edf1dbc3b746990edc1aac3ad076d8eda1db437ce881b1a338c6cc0ed91db032c0337736c86710ed314ced71dac09b412b873b4c76a8ed404da095c39da6e9b6233847698e7d36c06701266230ae91da43b447681de27678eb31d9,0x31a46238b5b15d6098e6d98d901a6633986350b5d084]) (by decide+kernel)
def s11d6_54:=s11s 40 [0x925f08b1f8978f44bc7e3aa3d1d51f98988278b084093c58440409bc4097974409797c40ea97440ea97cbb47e40a3f101265f101261026f981264f113024cde2c2126571611012677101261ca77101661267b105da5f205105f1035e5b104ca5f1035e5f105925e101ca58de1b6589e2036cb1bc584b13c58441637880932c6f,0x36c2049e2036c204de1ca1b657101ca1b67710c365f107]
set_option maxHeartbeats 0 in
theorem s11l6_54:s11L6 s11d6_54:=s11g6 (s11h 229 3747 [0x221dd83b0c6250a53bac7751f253bb07798ef21dc0fa94ef11de03bbc7773e753bb4d33bb076d0eb6367758ed91dcb05284d86f766d9dd469db0e9deade2c16a1f9e3d3e7eb2f0f9787e80a9c7fc35ea9f4153ba075a8ec21998dd7425ec677480221dd0779dce3b98772871c2e86a77215f3b80ef3b8c7711e67708ee008044,0xab67abbcefb1dee3bd838196d053bf4af9dde779df43bd4b33bf077d8efa1de23bb47718a9b15366e54ef93a93b14ef840ea77b8ef01d8a89289b46e56075b455bbfca9e673bd877a8ee21daa492b60853bd054d0a9a0ced55b56085b4957fb73fe0a76723550a00df5a1538ecd7bf6365edd7e6518387fc89c04fe3bbc75400,0x1d882f3022d9cad8cf0100443c087740f062d2a7828f041de63c0c7810eb71ddc19d2afa2b7d15e9e026faf8afbf9ca752b6eb2caf68aef7fe1d21a773bb553c0077fa3253b99192cb4b9e2f6aaffc5aa1dca8cd4efe34719ae7aad02a439d6a88aad6adc2c0]) (by decide+kernel)
def s11d6_55:=s11s 40 [0x19497c41b197c419997c414397d2647e21264be92e3f497105f1024a5b1024a5f19f105b19f105f1028e5f10b105f10c2a5f108ce5f11309e2087e61bc44c49b37a1188986f109365f423105f2d91f9158fc25c7e20394204df303949e2260729bcb6c413cb6c40729bd3ec40729bc416c97c411597c404b8729f986c7e7923f,0xaa97c554717c46fc97f7dc417c4]
set_option maxHeartbeats 0 in
theorem s11l6_55:s11L6 s11d6_55:=s11g6 (s11h 184 3847 [0xb812c21f52b31d2a8e354d6205109b812c07584dc0961d11d505875551568bbf624f5dd5158755e4f44adf61421a1431ecd82bd1a8c86bfe44e82830c8abfed292c034ae75250c909109b94a336d54a682484d491d5155e15d0587566b5cd14739b4d26d8ae974173456e7159b6ba5b9d77513819a28acd74ae8c8dbd3d23efd,0x3be862c688cc7b1f7cfc76c74b95ab5ad693ac10a452cf0b99280444a945a0110757c44e936775cc555f225526513a1d80449e144022766fabe396aa4aa27395f6c4e6660a3adab5a40a274866f5c9947fe09caca95ae62e6ab2f0f9787af6a27233651e64509]) (by decide+kernel)
def s11d6_56:=s11s 40 [0x309e26a289e004d49e26a389e85a30be85a28be010b4be85a38be49a88aec523f7991f926942b9268c2f9268a2f926802f9268e2f82187278c3a22fa01872f8c3942f8c38a2e801872e801872f8c3eff97c61c617c61c317810aa93c555117d00aa97c5577f4be2abbf65f602aa5f155285f1556c5f155145d155145f002aa5d,0x26a809e26a509e26ad89e26a]
set_option maxHeartbeats 0 in
theorem s11l6_56:s11L6 s11d6_56:=s11g6 (s11h 174 3881 [0x8f4b84fdd5e3d9cd7d15fbf71e2ef1a9894ee6cfbff16a8339b40a936d67c6262b5e0aa38b4477feb29895de168ac749b4e3f01653318b456d1df12f8c7b59fbf5a36e2d1cfd894fa3e768ebe97dbd1c561f80ae5ac710cc9facf262190710e90b10c41f508855cbe3847acf531c7b1775f5671e2d498e31eb19fb8658ece63d,0x29c4c563319b3f931098ccc4e63def38ade7d8aedd69eee5ca7dfb8db]) (by decide+kernel)
def s11d6_57:=s11s 40 [0x3cfc00f0479bc23ec17e704797c00208f37801811e7d002823cf61023cbc0020479f810e08f378e4411e7b403823cf60070479e400e08f3e801c11e7b0a508f2f90a84797c70c08f3d8e1411e7d10f1c5f041823cdc1910479f831408f3f360c11e7e0c2823cfc0030479f831c30479fa40608f3f3c0c11e7e1430c5e135444f,0x182823cfa3050479ee90a08f379808f2b9808f2f981411e774c2823cee2ae11e5f7c11e5e7c282]
set_option maxHeartbeats 0 in
theorem s11l6_57:s11L6 s11d6_57:=s11g6 (s11h 219 3937 [0x8a7c10f811f003dfcafddf3123b60b241ef60fbbe7bf0f7d769cb1f1ef8798ddcb4b1c0f133526655c50ff632b2c1fec79629ef62b2d9629ef0270054c92493e657c9f2273de84f88f7913e03de07bbba9649ef07e3fb80ae26fc9a49ee0e7ba073dd89e54c9ee6552a24f720ea64f751ee83dcc7b90f6834fb779ee2199ee01,0xd696f9f20098590773e3c1129a3a98f8e7b9f1a773e307c58a263473e087c28772064a2e7c53ec5412da46656473e242e90a67c41dcf7e1f0e01649f96b42d6c865bc87fb4e5648ad007ce63732d0c587c39279f332d212b075f3a93e19d3e147bf9679e02c026974b012397127bf0aea15d6c294f8434f0b52bbc7c18ae461,0x7bebb4e5628f7c08c2da1f22773e349e36b2d0dcc7ca0f770dbed9f262b1cd713ef1f79593e487c8adf3e3023673ef0da4d77fef3e2c23672d]) (by decide+kernel)
def s11d6_58:=s11s 40 [0xc1467b0c70a32f8ac85197de051975e05197cd84317e1062f420c5fe811e5f7011e5f09708f2f04ba208f3f045a22fa04411e7708508f2fec08f2f939a02fa02811e77f811e5f7411e5f62b1fb15942fb62811e770a108f2fe208f2fb168fd8b5b17c10c08f3785384797c5b423cbe5ee30be0850479bd10a08f3da01411e7b,0x783ce5f159785f7829a5f7920be0830519ada060a33d80]
set_option maxHeartbeats 0 in
theorem s11l6_58:s11L6 s11d6_58:=s11g6 (s11h 173 1073 [0x107cd1deef3ab16f9f323dbc7999b264f831edc1df07558f431e643ab1ef3db4740072b5462c07f79f303de87b60f546ff2dd07bc99f1749bfd9f3dac7cb3ed52b48569bf453e5c7b517f969ed7eb5aaff3e587cb0aca18d22b447b48f501ea21ce58779cad01ef03e51d3e3c5640c471e843cc51f89f2a3da062504f6718841,0x5115422f47da0fb31f64efa37bac853eb87d58fa60df83e8c4e18fa21f3c3ec47d50fb01f42ee3da7d28faf1f403eb89cfad1f3e3eb07d58faa1f4a0f9f52b254fa81f4e3e747d31a7d286ed592a7d20fa3273e887d0939f400ffc453e7d1ed3e783c78df43e747b88f3534f9c1ee03d587cd88f53d1879a1de7ca8f8414963d,0x1f7c22b47deba7de0fbb13923ee87dc8fb8115822ac7db8fb634fb]) (by decide+kernel)
def s11d6_59:=s11s 40 [0xef380cbef3804bef0c5cbef18ccbec62f0bef10bcbef04f4bef04ecbef0a17de4a2f9c785f78d8bef06175e0c2fbc145f7838baf0717de682fc4785f7810bcf0217d83c2fbc0c1527b7818b1bc13c0c6b04f031ec13c0c6f781951eda3c0c7b0c62e5f42f0c5f781861e5e06187b00f031ede040c7e788665f788625f7818e5f,0x34785f40f0b]
set_option maxHeartbeats 0 in
theorem s11l6_59:s11L6 s11d6_59:=s11g6 (s11h 232 2222 [0xc31690a7c0b688c711802b2145016d74fcd1f6c270c7db0fab1f4c2910529848c6749c81388294c246280ca1f9012311df4fcc1f963f2824618faa1f923f207df0727307e389cb1f8c27287dd09c91f8405b07da8a410e722fc0b61a7dabbe9f8aec27d22f87e21a7d28fc3744fc200be49e70a7d493d71eb8cfc174fc01f7e1,0x72423340b83bee8ca7f29a7f203761fc6e9fc43f847f00fdf3e6a7ef03e7e9816f1f3a3f74d7cd431905d023300b782d374fdc4e4a7ed82c61fb43f655cfd81fae3f587ea837667c36a7ea0fd3682a1023ba0a80c05f942692fca1473bef4fd20518290c0b702690919227049fa239190193823f247e30fd11fa03f3c7e704f,0x3a7fc0ff7147e84d4ff61fea3f7dfca9fe8eff4b5d3f4ff376b9fe03f607f90fe91f7ee9fe23fc07eb8fef74fed1f723fb9d3f587f68fd557e9fd80fae20a8feb1fd43fa5d3fa01f90fe7743bb1fcce878e0fcc1dc0fe414823f500b83ba52b4fe4]) (by decide+kernel)
def s11d6_60:=s11s 40 [0x7984c80c6f08d0c5708d0c5f9011a18ee1fa18ae1fb2031dde74317e4061863d809018f72032e3f219c82fc84312f863c82fc81e72f8acc82fc814d2f820d58d6d03563d800d58f618f58be2b358bf22b1764562f88c8627fe0c57fc18be1d218af80317b0062fbc0d12f867bc2fbc0a92fbc2c4f04f09e09e17de222fbc545f,0x901861ec9fc313e413f863]
set_option maxHeartbeats 0 in
theorem s11l6_60:s11L6 s11d6_60:=s11g6 (s11h 290 4027 [0x8403c01c88b902e6402c807057404c44034806100b201422e080485732010401c8030715c59d0056740102b6aba006400880090001ffe3ff95eb8aee4e7fd0ff71bb6efde79fb4233c2bbbbd6cfe50d3ad7abcfe51fc03f744e08a4409823f6425613f05c446708a1052605c4efdeeb89803ff5d3ff07fd8ffa37d897e3fe5d1,0xf7052b08aa27409cee8133a81290242046776a0444e81090200d01f2cd01e355f272c80e901c0917805d080b026320204034393824020802bb57d01b2018401dde7406880a90127500f20144018d4e1563e6aff4d00b27406480c1015200827280b9016202a22edda74050809b3a0221a01c40245e5012117440442ba9010201,0xef4051336948c295481090432084410482009cc207e408480e89cb207c40f446c903c207640d0818102a02ea4064d99a07440e48178a5411b02340809aa6d295081c103711ae40d84e1102f20524060da9a06a1c9c21394272446b1034205040cddf503277ee4699031206040bc3ee3a80a9a817102d205840ac815102920501,0x11a805d9da7412081c87dd6779ecda81888d2362646d903c206240b08198789a09c236881d903620564fd4134826104b20944124824103046929544688175208e41188229044204e4099]) (by decide+kernel)
def s11d6_61:=s11s 40 [0x18be1c218bc1c218bf20344be19f20bf202a4bf20b13c1482782905f9088bf21517da482fa0905f9050be72417e40c2ec8185b9030be3a41764682fc4905f904fe4f309904f08d1bc808d2bc808d2f87e8dc3f6415c3f6417c0482d80905f7d20bf2030549ee4062c6f052031ac1480c7b052031be406547b692031ee4061879,0x61a]
set_option maxHeartbeats 0 in
theorem s11l6_61:s11L6 s11d6_61:=s11g6 (s11h 254 4175 [0x35852ceb42a208c7b122a9ee5d7d68bbafdc2a2348e21091f904e193f48e11194723f1ba4e185647008d511440a500bbbe6624e4a294b29e56b1f883ed944854005dcc65d48c5fc93ea5248a5713ea4e088df5cfa3f09dca5711bcc99390271023f0057711ba4e4e47df3091f7591b857c4848fbc14e4a4c4a2905d852389a51,0x314921ba814f08c939332d8192452063b5eaf18fc2a436efd58c5a23581b668b5631c1c3840a4727a9909333e24429705463123811a2312d29d6773eda37f86fa76d1aec48b7b0a70b369976969031cee29cddba9dcfad77591927085233de14a9ab0a6c2d8c0e30190e9fbc8cb5e62d6981c45e4dab0a682319ccdb935b4629,0x48e311ca6f538ac8e42c7168b606513bbf6eed98937ebb8194118cde63c9a29ec9c]) (by decide+kernel)
def s11d6_62:=s11s 40 [0x5079cee0030f39ec31c79cae566189e12218b68e218be92618be30618bc2b2589e2b280ae5723f62f1f8acb62b8ac8c2f8ac8a2f8ac802f8ac8e2f8ac862c6f0c5725f62f0c5f1596c18ee2b21861ec5640063d8214d279c14d2b8a68a2f8014d2f9878fcc347e0830a69ac30a6943b9c0c29a770018534f62b229a5730f0c5f,0xa0f395c50f397c00f397d1c47e9263f0c]
set_option maxHeartbeats 0 in
theorem s11l6_62:s11L6 s11d6_62:=s11g6 (s11h 151 4240 [0xccd39fca27369a991591da125d4fa55914c2594dc8ec11d41b76f7d23a44759bd591d43dd5bec66349c4fe6af94c56531198c56b5abeb57c57d22b03d320d4e854e4e6049cb139469d0a4e4846693598b5645597d854c6fad0a9c2de8c1c3fe45182a504c8e87d989d4ee63731270847397335ccd633123984e13a4721b1edbd,0x59bc9d834c48a714f193aa14e24568bf446de8b7a80289cda7333b293e8]) (by decide+kernel)
def s11d6_63:=s11s 40 [0x219863d800c8627b7710c5f6050c5f1210c5e0418e4f0c754570c794570c7185f0c7145f0018e5f1c18e5f2911f86a8fe206395c31c31637820c70c6b0418e18de18e1951cc31c34a3bb60c70c770c70c30f60031c31ed074313c31d07431bf81431c31bc31c3dc31ec314897c354317c31f4063bc40c70c770970c5f1e72c4f,0xc1165b0c1165f0c13e5f0c10c5f8818a1de206187b880031ec0]
set_option maxHeartbeats 0 in
theorem s11l6_63:s11L6 s11d6_63:=s11g6 (s11h 159 4287 [0xa86f10dd05546fb6850c437086d90da21b4436486c10d50c86bfe45282a921ae435886a90d021a8434c8660f65432845291e6269511529608690a58273dd50c911e426d50d111e253286813a19e4335d432c86410ce219a23c04e29fca3a71d0cc219623bcd3fd50ca2192432086388ee1cc9d54014a4b218c43046e3100882f,0x23c8dfc2930ef43a48799de52615f43b416106fd21d20ad832290f221d843c442590d6057c6a1e043bd1343b89d0ed21d843add43a887490e82777439847b90e7748f51b8fb6f48f411ec6f4723d487310e221c0009086f10dc21c2436c87290da21c84129d0e321c443849eeed43645fa86e90d8115c43809d0df240]) (by decide+kernel)
def s11d6_64:=s11s 40 [0xd8000c7b00a031e8006b96c35c316c006b863d800d40de78313c01e0c6f0d60bf38317c0060a93d800c58d60031637800418d6001063d800418de003223d800ca8f6d00063d804018f60030c3c800c30f60030a3d800818fc014063f000d72f86b862f821c18d6d07063d801c18f618294bfa03143be80c30f6034063df80c4f,0x1a51ece000c7b00d831ec0040c7a001031e]
set_option maxHeartbeats 0 in
theorem s11l6_64:s11L6 s11d6_64:=s11g6 (s11h 275 4060 [0x753a20043f887d0ac97539160ce47c817b1444418dda00c6f51087ba20eea20c44143ee11042206440888091000fb843e5d43fc87f2bf80d8f77743f487e10fb7687d1a87cbdca5d75dd0f87652e03fe93ee43d44e408f802f2772fe50e01fc012ba887b9dc94283f7dda1ec8f7923623ad43d49d0f421de43a845390d720f21,0x1150e4e60b4947044504e510a4214a22dc4e2139bf688108fb2182428c87e1dc652d9118222eef645b0a5b3ba22c271088a911422264449d916a440444f029f21fe444488808fa02f843ec87c15e832070016b4296845a10e6749c8221ee916629685128a24221cea21a44309c8b22166ef510b2be4e5110a116244248450a23,0x256ea23e2c04d44a88948a4e115ee854444788941127224c43f99c8af77f4471ee83307037406c224a4490891912221f42889df74484890111f223c4470480017d223a68544447047f911b219c425480d0cc938aefb94b8774469da232f71f71d29749d10414ca772711d44204e30a6411f841943659108749c42206298c87e9,0x4811a89c3a89b913674901226a44d03829133226444c4898112f225c44b489611001160ef7f4484890111920ce1c103f607dc2]) (by decide+kernel)
def s11d6_65:=s11s 40 [0xd861458de0830a35820c28f60830a378614a8f6d030a3d861828f748313e906146f0870c28de60315cc062f980c28ee98315d30614770c2ae5f0c2971f830a2893f0f5862f8f58a2f800c1a27b0cf0018f60030f09ec006a06b3c189600f0635803c18f6003583d800de8f61060031ec04e0c7b00184f4f6004ec31ec006287b,0x30c2c6b041861ac30c447b681861ec29c317c30548a3]
set_option maxHeartbeats 0 in
theorem s11l6_65:s11L6 s11d6_65:=s11g6 (s11h 246 4409 [0xa4a66120c0d6cbf2b4a662c9c758959e4c47271c4e50a340ad63ee1e63aa8a6806ec5f406d432a60183f1ed7f27d0d1686ec15f63d5ad65e49c627ead26d34e5a490522977194ca2719d24108aab04a53202733e979332724f49f9240c0c011cad937d470616ea298dd31227e51c8b99e8acacadb48f49cacbc9b9e88c3c7a2b,0x34967b3212564bcdc958fc41f6c5a42a01b93b27a4693e8fc27e94a692cc9c45c91f8050b89154f931f7defa644a302be4e63263ef018231aaded3b4c8c8fbaf73aa4908358e52721d31f549693d24e43e64e4bcf456b69af24adf15299c48381815bca5516fde1b518556958e299c2b273092a942a5f297aa2bb7313b9fcd76,0x121633547d0f24280c28fd52b28132710b7aae4bda720153ae0a26729390598fc8eb4cac8fc6e9390cf2b24240c1892535975e1bd98f52b205]) (by decide+kernel)
def s11d6_66:=s11s 40 [0x862d864862fafe8fd07c7e83e18be703163786e05f388031dc7343178aec7e57618bef563f6c18b1bc1360c6b04d831bce360c776c18a1dc305096db060a13de20c5bc418bf89b063d87c862f9838fdb18397cc947e64ad8be64a18be18a0c3d861928f67030c3db60c30f614e1861ec3ec30c3d91b86187ac01861eb006187b,0x18a4a3b85c862785f862d864]
set_option maxHeartbeats 0 in
theorem s11l6_66:s11L6 s11d6_66:=s11g6 (s11h 164 4102 [0xc4628489918d230246308c49180231646248c50912031a6da5693a8c489ca2310461ddf4911031846188c29a5a78a7f0e8c2118314fe28a83a3045fe8c011811040062cdf4596230027248bf917e37df45932ff24400c5117d139406241e8be117b121eed3a26645e99c90e22f2062089b80d82745e0031bb9c06322f01cfde7,0x198232e46508c71198227024708721a7e51977491b3519677d2468d2a103a32a2a108ca084a37d464c541891977d247454191920e48c11910e541108c122e46408c9117a226c2a08387804125411191232046348bc9135231e425cd1c9161504425c89a1a8c210ae22fe46308c6091421a040d48be8a8022ba460c540117e231,0x8cc9]) (by decide+kernel)
def s11d6_67:=s11s 40 [0xc5f048031ac304297f6062f9b7862f7048ff81c7e186f4b637618b6ed23f7731f86281a2770cf0c50ee18a1637820c50d608314378628a8e618a2a3ba00c50ee15a189e15a18a1bc34c31437fc0c5bf818a1edd062dba0c5f7418a1ecad43143f04d862f04d862f84d86287e4a51fa52942f8b38fc59c317c59ca17c34a2c6f,0xd03163786e45f0ed0c5f1fd]
set_option maxHeartbeats 0 in
theorem s11l6_67:s11L6 s11d6_67:=s11g6 (s11h 203 4506 [0x114921286aeaadcc731292567cad4c72f29d1c92400640ea295aaed39398b99895b4e84ac91f031e5881673d4b74150a1c9c70aca86476a5428a1c2c67d31d615b056ca79caca8608e2019c357914a860eff5ad7aa5b684ee6fb4e4e596b5acc9ca39cb2552960a702ab6adfb856adfeb27084e60a861bca822afe648f166f31,0x54614b575549cc254a51f80db13947595a3521de5458a0754c26334f5492a298a24949b4617b271c4721bd1238c4943dfa4628eeea8c61e4931bde924a68790f66fbdf49240e96563a4959a02bf31cb4a59175249192d52a24ea56524d4bf6a9a4e65448af5d989494524910a8824cd4bf6a9a565442e68650d514cd49c72192,0x3b2a28ef5982a]) (by decide+kernel)
def s11d6_68:=s11s 40 [0x1252d8cf862d861472f885862fb1a8fdeb47e35e18b60836e35e60418d60830c49a848410635188820c6bcc18b60836e37e60418de0830c49b84841063706dc5fcc18be1911637820c88d60832237858862785886446f10d0c88dfd0317dc062f866862d865458d624618be19a18be11218961b916c7f4316c224313da062c6b,0x5d8e2e85d8e2f999862f943862f86]
set_option maxHeartbeats 0 in
theorem s11l6_68:s11L6 s11d6_68:=s11g6 (s11h 219 4558 [0xea77e91e82a4c49d3dfa49c15151c2c549226213301467e24a9244cc7524dca8abb0a3898ea49b1aec2898ea862926a5415d8559268f7e9520f9926475d4266e4750ec5b76f7d12a40474bdfa49817d58114a8f125e5f960652a303022afcb0228925c5f961d52824545ae4986a547892c29aaeb294c92b3bc57f3aea545055f,0x44a1528d4494e0bdaab22bdea964a250088d16bd8a512929a4e93252c4a535f732a54b29928c163d44262b399292252030a2f4a94310b0aaac9460938019b0cb09ab0eb08a893801251cc4ac24a24a109417bf4a93152a49927eec49c8138824f43ebc49c8138812a507324f82afee49325449c00938024f58e4c85124edd891,0xad72fb76f394fdc63fb15fb8ad69d4c92a27bd44a352540f7a948a4a79b7c9538b]) (by decide+kernel)
def s11d6_69:=s11s 40 [0xba23638a5d28b11b2e88d9b8974108d93c46c617446c617c46c5174008d974008d97c708d9750d47e86a2365f1c51f9458fca2c46cbe6e23f041764d0bb21b2e85d8e197447c2ecba17653e5d041764f21b1f85d90d97c70c7e1763865f11f1f88f85d97ca7c7e17653e5f0bb185d0bb185f0bb145d0bb145f001765d001765f,0x2cc716c2cc717c108d9350d446c]
set_option maxHeartbeats 0 in
theorem s11l6_69:s11L6 s11d6_69:=s11g6 (s11h 334 4609 [0x44a6735cbeddbce3ee31e1369dcc9c9e94f26a43dbef79d27d949513d1b9919452a24dc5dc6dc5beacfb4b3ee293899a96e3fdcdc6ddb129fb8e7999394529673c7a213cf73432725b353db63fb139959f78f159cc43c6dc5b8f3b3d1ce3dcccdcb79fa2becdc5dc6dc5bee4e3c7dc57138f371b76c5a7ef9c7b15f7abce3331,0x7d1adbefbb4dc6ddb1998f4279c466d1adbcf338f684ca69389d4f66353d987dbb6dcfd16f463db7d6fb9b8dbb62be8e7edadccf3b462de7159b63dadf7bcf9dbd1adbeb7dcdc6ddb109f6b6e78f7a39dadb63c2673a9f4c4e693a99090f1b716e3fa7d89e715b4f266e2ee36e2df4e71f33f7371b76c467ee13ceb299cd3c8f,0xb5df997dbb79c7dc671fdcbc5b6a579c263349bcc43eddbce3359b56]) (by decide+kernel)
def s11d6_70:=s11s 40 [0x2887b96c3dcdc4b6083dc96083dc9e1ee30b61ee28b61ee28be003dcb6003dcbe383dcb61ee6324f2a11f95087b97c9447e4a21ee5f0b32472585990096c2cc714b623e1665b0b324f2d85992393c2cc112c2cc113c8047e1664025f0b31c52f88f85997c93c7e16649e5f0b3185b0b3185f0b3145b0b3145f001665b001665f,0x1a0be3b417c3dcc64965421ee5b0f721b2d9]
set_option maxHeartbeats 0 in
theorem s11l6_70:s11L6 s11d6_70:=s11g6 (s11h 325 4702 [0x9cda733c99193929a4a69379d4c2706714c4c84989432ae43c4c49294329a6ddbed34f714e710f129e09f99a98fce2eeb6bcd14f47a3ef6e4e6d3432764626a5bedb1e32f168c4c94e78f15b43eddb8f1e949cfd878b19b93332731e2bc7226e2ee36e2df6fcc7949f74f775b448cb7efd371b76c7dde79d6d5f4bf47dc57131,0x4e3fa65652733d9909687b7dcf7327d4949b8bb8db8b7dfbf45dc469fdf7a6e36edad263eedefa393e97f76fdc63e26b29d4c63db7d6fb8f6dbb8f7d1371b76fdc26bef3c7a3ee3d1684c6713c988cca713e987dbb71fd3ec4f38ada793371771b716fa738f99fb9b8dbb6233f709e7594ce69647a25339ae5f6ede71f718f19,0x2d3045439bccdd76e2dbb884d27da4fa21edf73f4dc6ddba9ac27ee213efa2dfbd]) (by decide+kernel)
def s11d6_71:=s11s 40 [0xe28de6041c51dd30838a3b9338fc99c517c01e10737800420e6f0020e30fa0041c51ec41c21780083843f12e8fc012e97c47c017c10e10737801c20e7d003841cf63841c61ec70838a3ec21072f421c20e7e3351f99a8e2fc4107187e8820e28fd1000839fa20e1073f2538f8924613c924513c012493c712493f40c2fe8145f,0x3ec41c61dcb847e5c230be0841c51bc41c60a3e8838c147ba420]
set_option maxHeartbeats 0 in
theorem s11l6_71:s11L6 s11d6_71:=s11g6 (s11h 285 4791 [0x4ea7933926e36edfb8e71cf39f56b2edefb9e5c4d453317bc984b9e5caf5e64028926a6badcddf14e26c2ff9b98acce48c4d9536d5b53698cda5c98f69fdce4dab97894c4bc8454593d8914ad8f16cbc6ddbec4e69315b63fb6c7ace693149ace6b584f3b7dec3c4a7dbba78db8b7d09f69eef6ed84fdc7b29afa5c5bb7f718f,0x674a9cea2d399e94f1c792154e2509b626da4722486538d45b136d239124329c6aefdb3315d4cec9b8bb8dba4dbe8f63ee9e337d7b17759ccb4b4ee7f32e3027fc93ca6eabb9cda6632c492154b893ca6eaa7b99a0a43a8aa91cccd9538d5ab5339e1699eccd9ff242a938a5429baa712f56a273de6612f5e4fe926d4dc5159a,0x2738943c4e693252966ddbec7a39fbce702a392133a48b54f12ad4e15e966a734e4628966a733b2da4]) (by decide+kernel)
def s11d6_72:=s11s 40 [0x3822cb71070459ec704597c244716e20488e3d8e09f2ec41c13e7d1c13e5f0c11c5d8818238fb107143b9c8838ef1000e3ec40038f65f63f885f65f1c5f65f5411c5f83d1fc483d2fc40a52bc41c14a771298838ef10617e20e187b8828bf1070a3ec4845f89a061fa268147e880341fa20ed07e3f51782107186f0a71071877,0x11070bc9bfc0e27c4f038df1071637c40438de]
set_option maxHeartbeats 0 in
theorem s11l6_72:s11L6 s11d6_72:=s11g6 (s11h 190 4632 [0x6244c70d4e98d931a26324c6098b8698b131526284c4cd4c489889310261e4bec961bb6a61c4c3497d8aef761769a32bbdd85da6a61868d30c26164c28984bb6a6106b53874a03d8983869831a982869e62509d5260868d303769811b2f4c0498012ff25fc4bf41151a97e3a97d92fa25ec4b9c96c127325f4493090e12f9271,0x30f2612312898186fe26004cf499e131526764ce899c9338266e4cd899a932826464cd099993032630ec698d9a6379320263a4cc84ea92ff272bbc993932226624cc01d293060dfa4bf898d932f265c4cb4996132b26544ca499413273530626264c541bf06993132501ec6a5fa1a6484c8c99102ed26424c80d4c7c98f131d2,0x4cd89d32a261c1a6424c7898b130b369e9808699a932926484c34985133426621a6324c4099f9333267c4cc09931]) (by decide+kernel)
def s11d6_73:=s11s 40 [0x4be43a28be6ea28be66e3f8866e5f8860af10c0a3bc44c28ef10017e20e2fc47c5f88005e4dfe0013e278006f880281be2003c6f1271fc41272f801272f801f72f9db802f8b58fe20b597c00b597e2002c6f880011bc004597c004897c004f97c006097e2002877391001de200187d880051ee2042f440010fd10217e200507e,0x10f1051bc8747f1087]
set_option maxHeartbeats 0 in
theorem s11l6_73:s11L6 s11d6_73:=s11g6 (s11h 311 710 [0xfb536426c64e4eaba5d0c226a267c3a526264d40ffd36226c21ba0ade90ae4d3c9b0135f269c4d79d97d35d26244d349d35c26b61a6b44d649ac33d35726acae9aaba9aa135326a422b4587935126a01c90183934f269c4d349a604bb096412e49a5934a67a6924d209a39346097612c89a2934426860b4ddea6841d34126801,0xdd89bc937826b24d709a31341174d849b1ba9a2137709762fd4dd9d2e9ba9ff866e2d9c9ba04b226e64dc89b59367361d54d7c9ae833826b64d6098d131425f84b149b8934021d02a749b8136f3ff4bf09b7136d174d609ad93452680ea6d84dac8608b6026324d509b53a9b4936826ce4d985d36526a67798944c609a90bf5f,0x1c4e349c61bd2effd3760cc657782ed3530c3ba7164e289c4937b26e04d5c5d388270eb76d386270a4d689e5d36026bc4d6898b135626924d0c29a110ea153eea6f44dbc9c2138326aa4de49bb937526dc4d209c13a9bc136d27022e9a3936c26d04d709ac931b262a43a454f138026fe16a89bf03a426fa4d049be137b26f44,0x34ebc9d713ad27444e84d4e349d613ab7bdb4e489d513a93ff16a89d413a737b4e989813de9d293a47bda34f6a6b227549d193a227244e30981069e1c009d527424c109c8869d0139f43cad1a73c4c109ce939c27364e689cc90c318364e609cb83633469cb139527284e4c9c913913469c8138f27]) (by decide+kernel)
def s11d6_74:=s11s 40 [0x37c41858df1010c378c08b2f84f8c2ec409f187d09f185f0c1185d8818230fa18230bf10a0c3b9c8830ee4963f884965f24b185f665185f3c71fc43c72fc4c05f88285e4dfe0513e278146f8828b1be202146f08b145b8811628f611628be12228b71024451ec244517c27c517e2141477391051de20c147d883051ee252146f,0x2205097e2622fc4182f26ff0309f13c0c]
set_option maxHeartbeats 0 in
theorem s11l6_74:s11L6 s11d6_74:=s11g6 (s11h 245 5011 [0x49e4a7904f1c9d893ae0accaef122a3f32a6ee4380278c4f144ea93c4278624553c69e11de9cc9ffb53c127804edc9da93b2277e4ec09d685669df13bd0fcaa9a7784eec62513ba27721a7a74e6169aba94ec8cfa72e0bb417613b8276e4ea1de53b6353b54bfd253a7274e989cfbe48d3b427664ec84128d3d3b127604e8cd1,0x9edb3a7ae4f689ecbb4f609eb93b3122affc3a40072aad4aa127ac4f5401c9d481ec2455398e203d847aa7642a8019c1391ea1e9ea13d327a44f189de13a50d3d3d127704ed89da1e4f69e813d3cf273a159b65ddc8fcea98d3c527764e909cf13ce27384f109dd13aa279a1b094f0c9dc93cc27a7524e809cd164a7964f289e,0xf9c9ef93d6274fc09ee93db27682a90d974f509d3ef27cc4f789ea8c6b27d84f909ed13ee27da4fac9f193d915deed3ba94e7c57693ec27d6aa54aa327d47529f493e805da24142c227a675263893e727cc03d8482a7ca7fe9f213e327b804409cf93e2554a5511a9f093e0057c4f489ef93de074a4f70dce42b13dd27b84f60,0x4fd87a893f527e827489f993f227e24]) (by decide+kernel)
def s11d6_75:=s11s 40 [0x417933f8284789e0a19e2142c678808a19e21408b3b848942bc409128778813e50ee18250af10304a1de20569433869c42867885265729328578852650ef13e143bc47450ef1026ca1dfc14279408b2f848942f860942f9498fe27c2fc4745f39e08e72216339c0912b9c0c12bf86c4f6c1165f0916c5f6c13e5fe0b1fc42857,0x910c12f86084f97e213a97e20a897e21]
set_option maxHeartbeats 0 in
theorem s11l6_75:s11L6 s11d6_75:=s11g6 (s11h 179 2520 [0x82828504dafd4121bd41128205030d501ca02940f6bf5038a06940c28165028a049408280e5018a0294040ea009dea0113ff28003d209d3fe24c6a00140328043d20a00940024d3ff27fc4ff46f4f6c9db135e263c4fecd8d3fc4be9fd93fa04d3b5263a68d9454fe4d4fe06f4fd49fb13f327e83d44134fc8d34fd09fb8de2d,0xc9ee93b826c04c848778ab210ca15e14181bd40e28165018a12941f28545078a0d940f282e4318a1207afd4292850508c6f5074a091427284c5094a0a026a121423284437a8424edc9901a85b8ab128345054a06940928185028a10141f283c6a82650749ee141c0576506431a83650686f5064a0c1417282c4314a0a87afd40,0x34c88a19826a161a9bb1a9d43228624c1ca18142f3ff4dd8a17142d28584fc4a10066f50a]) (by decide+kernel)
def s11d6_76:=s11s 40 [0xe0d1fc40852fc4d85f09f2c4f0413e4f09f445f4013e5f3cd1f9e684f97c27c49cbe3ba3f1dd09f2f84f9e397c27c414be13613e5f09f17927f809f27c409f2c6f09f08b2f84884f97e21e697e20ee97c304b13c106093c305117d006097c9d47e1824ea5f1511f8a886097c3e4304be1822f24ff01824f8818258de1821165f,0x383c7f13a17e2382ff8404f401165f]
set_option maxHeartbeats 0 in
theorem s11l6_76:s11L6 s11d6_76:=s11g6 (s11h 234 4871 [0x64c50749d0143c288250ec35110d03cca21bb50e8d03b8a21144128384fe4d2ad0df45960d41c0226681ec02a4a200dd43f5bb6a1f143d0d43c287650e89f13be9dfc4f889929aa1c85932ff50e10b29566181ec0449db54370da9ef93a8601a86c506c9ef13241bd41b273c50bccfa86450b8a1a869919431285a1a8687fe2d,0x1449bf1ff9dfe6a65c4fa49f29361265c0ad5bfd9f4e5c17693e826fc5140996945028947fecf857e0b009f3932a26f651209d9f513ca0f13e6265237a83c4de8a2386a2719f4ca0a24944633ea26944c76d4c30ffd9f4c9ca25944a13b05114ffce69d44926185120a239a735118a2293e436a213b50f8a1eb5f8c6a0e93e32,0x5170a329aa32145e0d546a8c65170079945d28885184a30145928c46a8c2516c3581aa30145901dc5168a21945f27d84cc49b6145276cfb3e9f5933026d05144cfa8bc5174a2e06aa28b65168a2c86b026c46da13b93ea05da51602d5132f28b04df8cfa898515ca2b145528a86d45328a45]) (by decide+kernel)
def s11d6_77:=s11s 40 [0x1164f34f08b2797e8fcbf422cbe11624e5f1b91f8dc84597c22ccdcbe1161ca5f09708b2f8458bc93fc04593e204596379a7c408b37c42fd2fc41b92f848962782091278489cf93c244fdc9e79e3f0913cf2f8db8fc6dc244be1c21225f09117927f809127c40912c6f8812273e6f09108b2fc43cf2fc41b72ff8444f091445f,0x440f1278d58be20d593ce745e116589e0822c9e6a2]
set_option maxHeartbeats 0 in
theorem s11l6_77:s11L6 s11d6_77:=s11g6 (s11h 244 5219 [0x46a390df83255aa8ec51c46f0a754946a351b9d9bea35a1c948aa3a946d28ec1f6df5a15386a3a93998a4ea833828e851ccda8e451c452ab7a2d61394aa992a8e018387fd46f75ca55c1393aa51b8a369aa3613c492a153a8d01a8d68b254aa8d2519cef51a8ef51a8ef4e351a46656056a8d0519cffcee5352c6566a33075a7,0x90e1a908687484a55486290a521073abbcf4a9066a90452042d892a528949c540552a539d5ffee2a55d86435ff2bbc4eaa90051fcd39d547d256aa3f06a3e9de65ab797feef2ae455d09e54b94e9551e0377a8f851ecfe49f54bd4751e8a3c8ea551dc632f6a3d1deef51e89c6a3c8bcb558551e0a3b95d5312c24de04e992a9,0xa3e147b28d62b2ba5d4f59385475238a3d05ea47148d2918522ca451dce89ed24ba9f4a92a8e3a8f451a85a57cbc9ef24c29fca932940a982bbcf855208377942a98a9dc85224a440fc55204622932a93abbd487290c5200a3f09a54a15dea42947f0c6a4410056fb6850c26d4aef2]) (by decide+kernel)
def s11d6_78:=s11s 40 [0xc7e2224065f111185b111185f111145f002225b002225f1111c5f045464f2a3445f405465f2a3185f005465f2a3285f83f1f951c1f97d0dc7e9523f4a92a32ff088fc10d893c6c5117d00d897c6c58e49ec763f1b163b2f92f8fc6c497cbe4663f2331b12f9fc8fc6c4fe4be362d8be36230be36228be006c4be36238be1e22f,0x1114372f91988897c80]
set_option maxHeartbeats 0 in
theorem s11l6_78:s11L6 s11d6_78:=s11g6 (s11h 221 5263 [0x6a4e5f6b7df73b7a316fadf7371b76c7b6e78f47eda2df6d8f1de64256d3272385be972b5986c48d2b79ecfb11dbef79d3bcfb233d15ecc849b8bb8db8b7d79f7eeeeb598f53371b76c4e7ee39f3c7bd58cf3bcc566df6d8f4fd88fee9c7b1cfd1a78e31e5fbe8ac7dfbac9cf247292aa4d2944a60aa18a86a957c255416916b,0x62b6e4fbd5fbaf9499591af26465bedb1e35b46a79c3c5b9e3c7bb3ec3c7271e34f5b47dfab79e715b47a5dbd15ac7d8e71ca69318b48410b483d37a3e7]) (by decide+kernel)
def s11d6_79:=s11s 40 [0x391f804392f919802f821c1be6f003837cfa00706f9ec70c0df3d8e141be7d3d11f9e88e2fe8181be7ed02837cfc03406f9f87680df3f0217f258217f278bfa22f8bf942f8bfb62f8bf8c2d8bf8a2f8017f2d8017f2fa9a8fc5fd4d4be9563f4ab17f2f8889a993c444112c444113c445017c444a17c445b17c9dc7e2224ee5f,0x837cde00606f9f400a0df3d840df2f00081be7e4]
set_option maxHeartbeats 0 in
theorem s11l6_79:s11L6 s11d6_79:=s11g6 (s11h 181 5312 [0x294dcfd539ca703bd3753996ea72bdfb6a9c8ef54e37ba9b81a9c4efddbeb7dd4e176a703b6eda9be6f79ea6f3aa6ebad53703a9a85348a6794cb299011d4d329a25338a6507535d93432a6694c6298a49ccd4d629981cad6192aa6d94da29aa698b42f554d929b00f535ca6b14d5298859b7df514e70f5350a6994d022916e7,0xeea7c14f5229538cb389b54f929f00b18a6e26646574a9eeea9ec53cc927aa721276eda9ea6f6a75b3d4f3754f4354f3773cba9e4592d3cf493da9a9de77d4f107d4f007daa7714ec29de53b0a7725ea769bedaa7523c6a761ff580154eb402aa7520255384a6e94e729c65388a6f95f4ea7490a729d04]) (by decide+kernel)
def s11d6_80:=s11s 40 [0x630be00f4cbef6a3f5371f9bb9627a1d8fdec47e6ee30be6ee28be00ddcbe6ee38bfd037cbee037cbe10a1be5fd81be5ff81be5f741be5f0a10df2fe20df2f82181be6f0a70df2b8538c0df3b87d8c0df3bb1e8fd8f4617c10a0df378c141be7d182837cf748506f9bcc06f95cc0a0df3ba6141be773391f99c8a2f803c1be6f,0x58228be00b04be58238be7a6589e7a650ae7a]
set_option maxHeartbeats 0 in
theorem s11l6_80:s11L6 s11d6_80:=s11g6 (s11h 150 5314 [0x5867665e4c4b43622a0a20f57a7a66654db15ac429c662a9d25368a6c8c5a2a084294602a9d05360a8194c62a04540c9c0392c90f5408df7dcfde75405d539ca62be6a7f94f129e06a9fc5400d53f0a8094e00b564fbd50037ef53ecd77ed53e8a7f94fe29f27753ed6ea7e9bef7eed53f0eea7d94fa29f253d8a7a14f229cc1,0xd3d51a37a5d5192a30545ca8a95160d51518e4543ca8a151334dea8888372a26ec3c83536d54485fa41b151137beaa20543ddf5aa87150d2a1a5428a84950c2a166aa106aa140bbca8495082a0c541ca830381169685be210]) (by decide+kernel)
def s11d6_81:=s11s 40 [0x683b80d030fa0340a3de8085e01a021fb4042f8051a0fc01904be0075cbec7e00be007d4be3b41637821da0de3b4143b9c1da0ee007683e801da0f63b40529dc4a47683b8ed030f63b40a3e8ed044a7e85a0bd087683f42d05f1ca865fe151c5f3552c4f3552857355145f006aa5fe131fa9d8fcb04b13d4e47ef6e3f2c1185f,0xd058de001683780d050ee700]
set_option maxHeartbeats 0 in
theorem s11l6_81:s11L6 s11d6_81:=s11g6 (s11h 142 2800 [0x254609ba3aa9c1537097254d8a99952e2a5a79aa5054d4d54c4a9a15272a6654c8a8a95312a605498d5418a9795242a465488a97822a2a5c54b4a96152b2a5454a4a9415272a4454991fdaa4a6aa48548ca9123fb1f6a9086a8f9a84e15212a4042743edbd547ca8f1bd5474a8e06a8d95191da45470a8d15180daa8b93aa361,0x2a665518a9095192a90551caa29544755312a865518aa295442a86afd5480588951648aaa8903092a0ef5155422a8212d025d9540097254fca9f153c096854e025c9374742c60e169953a2a6c54f4a9e3adaa7612d0a9d0bf433c16d44d105d5392a1]) (by decide+kernel)
def s11d6_82:=s11s 40 [0x8fcf5c56cbe7423f15b3a12f8ad942f8adb62f8ad8c2f8ad8a2e8ad8a2f8015b2e8015b2f8ad8e2f82d050ce7341633e81858de0b40c37e82830ee7340c3be0d05f667185fe17185fd028b1bc168146fd05051dce681477d03051f740c147ba5a051bc21f40a3798d028ee9b40a3bbed05f373145f643145f01a281bc01ed06f,0x3228fc56d914be5f23f15b2f92f9eb]
set_option maxHeartbeats 0 in
theorem s11l6_82:s11L6 s11d6_82:=s11g6 (s11h 137 5431 [0xaf155c2aa2ed55d1bb76e9d55376d8f4fdaab81d5567b9bc71d55b761fded3ddd55a2ab2eaaa4774f55483aab0b75549ee5d55776aab155577b5550aa9ba5d5522aa05545daaa01d3d54f1c94939d3aa8e311884f154834e65359bcd54e2a986aa9a6aa945538d5524aa6954b3554c2a966aa945524a9f8754f4a9c953e2a761,0x13e76fbde74eab03beaac45584aad955427bbdbb7d5579dfba7aac05578aaba5fef6edf4baabcf7ef3d55f7472ea]) (by decide+kernel)
def s11d6_83:=s11s 40 [0x212d802212ff1391097e1147f08a4425f51b1fa8d91097c87f894be43e88be43e50be43ed8bfc463f21f8412f9eb90f97f8847e43e30b643e28be0087cb60087cbe4a688be8094cbe4a650be4a630be4a628ba0094cba0094cbfc3e4a65f8431fc2192997e1047e8c63f4632532ff0e8fc56d117d00ad97c56f86cbe2b7c325f,0x362212f9108c2d9108a2f802]
set_option maxHeartbeats 0 in
theorem s11l6_83:s11L6 s11d6_83:=s11g6 (s11h 161 5475 [0x75a76e7ea78fb1edbf63d2e3eedefa5ca7df757c69fdb7d6fba788fbef4bdbb7ee5fbcf1e8f4bb55f1c75adbef79c69fd8f7a5fdca6df6d8f6e7e8d3fb1f7edb97eda3d6f4b88c5ab68cbede8d3fbeb7dedcb8f7b68e33ced97dadf7bcede8d3dbeb7deddbe97edb9e3d1cb8e76b6d8f89ecc75ac759ad66f97c7]) (by decide+kernel)
def s11d6_84:=s11s 40 [0x5ecbfc663f742f65fe311fe217b2ff178ff8b47e2f63051ecc0bd95cc0bd8a3ba617b14774411fa208a2f8017b147b17b085e002f610fd08e3f0108e5f3d7005f00385ecf7085ecbcf723f3d9185f3d9145f007b25f1c7b25f6471fb248fcc05115f8ac7fc523f3012857301185f301145f301005f3011c5f221445f221285f,0x71a8fc5ec214bfb]
set_option maxHeartbeats 0 in
theorem s11l6_84:s11L6 s11d6_84:=s11g6 (s11h 156 5506 [0x8a6914f2765448a696fbee7684d676f3d2a67df1646d8736f6fde336c49d7da53129a7bbdbb7defdda9eeeb09c8968a4c9c9f94f2ba644f6b8d7cf733d3529655cc39e97b76fdfbcfe976f7dcf2f127bcf733d77c4271e5a3397894c72f376ede5fd8fbc7ae27d377dcc5a9d27136ad9f8988da26f16ad3c56d2e2b5abe6f4eb,0xbb96c0968ade4b297d2db5e494914f276544]) (by decide+kernel)
def s11d6_85:=s11s 40 [0x709a14bf09a0cbf08294bf08cecbe25308bf08854bf08616e10c2fc21c30f708517e10e147d6810a52fc26812f0e64d278e53d2b8e53d2fb258e2bb258e2ff417d2fb817d2f8be84297f60be97dd0be97f10be97c5f460a3d9817d2b9817d14774c2fa28ee005f451ec5f4217800be843f001c2fa7b842fa5ee82f65f702f65f,0x8439238de390fcbe87a38be0210e3e808438f]
set_option maxHeartbeats 0 in
theorem s11l6_85:s11L6 s11d6_85:=s11g6 (s11h 143 5479 [0xadebb8d34dab4acb6708b0adc15bc2b7656e8adc93e756e1dc7ab6e1f71e34f56d92f56d4ada022c363d5b30fb8f56bcad580ce0ead913ab5c56b4ad600cd2b6256c0d56bcd56b91ed56b5dc7ab5856addb63d5ab0e380961d5aa009a1c03f2b52b7dbe3b7dbed77fdaf9f5faad495a83bead425e316ab4e5644ad315692ae21,0xd5bd2b908fedaae123d5cf270fab9c56e0357341f5730dec63572c3ab945724ae4224ab8e97c7ab8c1ab8a97ab88570d1f0e403c2b8457051f1655c02b7e56f8]) (by decide+kernel)
def s11d6_86:=s11s 40 [0x97c70c2253d8e225147d0a32252f71c8e2fbdf8e2fc20d12f867c22fc20a92fc22c4f05089e0a117e1222fc2545f6908be82117e171b97e11ea93e10e493e10e497e12a197e121f97d506117e121e97e1562fc213d2fc213b2fc2285f8528be72117e1362f80845b0108bf08717e12e2fc21c58de0a10e37c21c7aa6f1c91c4f,0xa52252f90a912]
set_option maxHeartbeats 0 in
theorem s11l6_86:s11L6 s11d6_86:=s11g6 (s11h 240 615 [0x6a3d5ec36aef1aaf5a5eae215ea2bd20a191eaf415e72bba57991ea9386e72b805794d5790af195e22bc25780aef9df5778aee95b838976d4ba92b50565ca9312cf2bb8576cd0fcbd5da2bb257605d5d7743262b7078155d6479f401b891abaa6aba897aba6574837215b32b9e56e8ae88aea4bd5b92b7c1c6ae815cd2b924f1,0x5479f425810adf96034bc26357f4afc9b56f8af1152c271ac0458041397abfe57dcb0004634bd5bd2bc2575467a952b25a01ba0692cbd5ff2bf857f92f5718afe95fc2a548f54952f57ec98015fa2bf257d897f15f82b8257dcdabec57d4afa1529771eaf993f6af925eaf895f01f3a56ddd8d5cb2bde776dc5554a0af725eaf,0x152f0eb0b96152618570ce65616355b1771e32bbc1769a9861615771eb0a16132c2409a7376d5ba2bb254b9d8c56114bd60d2c086d5f314e5e388c656e4aec16102c1e8fdc4554b49688fa21f3c298dd234565eae5160e2c1a6c465141a58312f582d1eb051bed60904ee8f58212f581cb03160]) (by decide+kernel)
def s11d6_87:=s11s 40 [0x1291c28fa30517690e146d0871c28da6070a3a981c28fa9870a3aa61c28fa00717470c28a3e8e7c28fa0870a378e2828fa7070a3e8e1828f20070a3c801c28fa14a28be25228be30516c60a2fd21c4f3038ae60717d30e2ba61c5f0038b600717c73e2f85185297c4a428cbe38d84bf06a38be0871129bc00e2253e801c44a7b,0x870a368e4428fad070a3e8e0a5147d]
set_option maxHeartbeats 0 in
theorem s11l6_87:s11L6 s11d6_87:=s11g6 (s11h 187 556 [0x162335f0558acb1616330546587cb1a9a358d0b19bb4eb1716262c3458c8d56d8b18962d2c601b6b17962e0d80f7ab6a6ac5a6ac5858acb1516252c5258a03589cb1302d4355b42c4a5890b119622356210d62076b0f961e2c3a58701f684c6b0dbb6ac340ba11e151bbf756cdd8d5b20d6160df62ba81341df58641f58601f1,0xbb1ac981ac965915d8d3ac92591cb1996442c70eda9c6afda35928b2496462c605900d591835920b2396462c5258a0d58fcb2316242bf5914d5910b2196422c820fac800fac7ef758e4b1a16312c54586cb1f3b1ac4a58b4b103b6ac7a58f0b1d963a2bf1ac525891db43e358e4b1c16332c6e58d9da758c0b143a9e358c8b11,0x164d158c5928b2416392c9eed64e73e9eb26]) (by decide+kernel)
def s11d6_88:=s11s 40 [0x617c714187b383861ec70528c3d8948e187b0a71c30f61f63861ec711b8c3d8ec030f63861635821c30d6386223db41c30f60070c3c801c30f614a30be25230be14e38be1f638be3b017c10a27a2145f14a8bed0517d00a2f94145f3828bf48513cc0dcc0a2b98145f4c374c28ae98517c00a2d80145f1c28baf8517c70a2c6d,0x30bf80]
set_option maxHeartbeats 0 in
theorem s11l6_88:s11L6 s11d6_88:=s11g6 (s11h 165 5712 [0x93ec635d29c565c2b4da1f1f6ee5ecafa9da6b31298cc5635afbce57a8cd6636524249c8159079c4ee6d909578c7e152053c6b1a78b569e3792d275fd94ce6ee5db931613336c9c7158ef785aa6894916c65379fbea6d168cf5f6b2f368939d7c26d36ccf5f168c52cafad0a889e31ed14b43767b97eafb68bbac2a2355fb623,0x27853d8724cedcfd8d74e7b18e665baf632b2c1fecb85ceb31972aafdfc974ad3b13]) (by decide+kernel)
def s11d6_89:=s11s 40 [0x8fc4a5015c3b47e252d8ae25200be25238be25238b1bc4a410e378e445f6838be38a17ce0e2f894801c7d1290038f625214a5f1cf7a5f0442a4f3842a570042a5f0a11f8428fd10c7e25242a571292152f8e0a52f8e0a12d8e0852ea218e2f82184f1888bed0617ca0c2f8c945f3830bed8617c29c617c3ec617c70c2d80185d,0x94962787f]
set_option maxHeartbeats 0 in
theorem s11l6_89:s11L6 s11d6_89:=s11g6 (s11h 121 2761 [0xb22966976358acb1016232d1a5914b4616203568b00785704b45168315a85a08b4516892d105a10d0b74b4016872d0c5a14b421a5691be8b2c5a0dd85b66fad0a9cb4116812d006fb6acfe59f8d59f0b3ebb00f0ae01aadf9a36d67c47ac6816cb8ae4ed3acd2ec03a2cd64eb3dbb4eb3d16792cf04e1179a9d6332cee59d83d,0xedb1acdc5a4801e169135b68dab4806b4a9a01e16942d265a48b4896902d1e5a34b37168e2d1cec6b3586]) (by decide+kernel)
def s11d6_90:=s11s 40 [0xee412ff1f8e2f8e1bd2d8edc5de3d1c5f0414a4f0a554570a594570014a5ff83fe83f4ad1f8e0a52c6f0438294de0070529f400e0a53db4285297da0c294be8ea389e8ea38294dfc7638294de392b4be676589e50cecae00cecbe17e3f1231f97f8f8294cecae14a6765f53f1c4f0bf1c5b1231c5d1cf865e1c5fe5e1c5fe5f,0x7043f0e085f1ca0bc007283f]
set_option maxHeartbeats 0 in
theorem s11l6_90:s11L6 s11d6_90:=s11g6 (s11h 185 5413 [0xd5aa0b55168e2d525aa0b5393ac8a5a98b5286b103b18078ec03c2d4a6d3d5c77635a903ec03c15de0bb4d86556172b8c18eb4f9b178cdeb501ab4f16952d461ad442eb50bab4e9b375a816edefa3edbd5a7cb4f1ab4e86b4d9ab4c16962cfe5a7035a68b4c96972cfa5a6cb4d1aae29aae21ab4cbb6c7ad305a5cd09ad2c8f1,0x8ecb6123d6c1141e066037695d6355d7756c02d7e5af8b5e96bc2cde58d8b20961c4bd6b02d0aceb37bdd63647cbd6bb2d745ae4b38963a2d700ba03572cd4eae51b2f5ad90e2a1ea2b61d80485ab4b558ad7356b72d6c5ad5dad685a24d5accb5916b12d602fd5abcb5716ac2d5c6da56a82772d5a5ab0df616f1a14316ab76,0x2d8c5b14b6216c32ce45]) (by decide+kernel)
def s11d6_91:=s11s 40 [0xc0038f27000e3dac1d80585b1cb0b60072c3d801c10f4007043d801c4727b600071ec00e507a003941ec00ea06f3c389e00f0e378eb05f1de8be10638bf38717c00e0a93d801c58d60071637800438d60010e3d800438de007223d801ca8f6d000e3d804038f6007143e801d28fa7000e3e806c38fab07e01617c72c2f8e085e,0x270e3d801c50f60074a3c9]
set_option maxHeartbeats 0 in
theorem s11l6_91:s11L6 s11d6_91:=s11g6 (s11h 423 1773 [0x5b78b6e96dc275b6cb6d16d92db058d4b1c16432c3c43d87be0adb14202558ae42e40332eeddb5878b1abbeac866ac70575cb6b96d62daa5b50b6996732c785b08b5c1a35b48b1a963837beada25b40b6796ce2d9a5b30b6596ca2d9259c0b1b96422c3aaeb5896a22d1e5a19adaace0ddd5637141e1d740cc0fd3756c82d8e1,0x2c725b3cb6196c105d45ae4aa419a0e005760d57eb70bab6706b1c96e02d9a5b00b7a96df2d7e5bd035bccb7716e82dbc5b30d5ab835bc8b789ab6e96cb76b739ab7816dc2d225af8b7796ee2db65af49d6ed0d6ec2db45b29da76ad585bacb7516e92dd05b9cb6c96c90d6e62db05a40b5e16e52dc85b8c35b88b7096e02dbe,0x32e025c00b7f83e38195db76d577c9d6d62d8c97f6b0d86b7a96212d664f2b78aed06b0d963d2daa5b14b5d96f97635bf91eb7e96b2356af0fb5bf0b7da3d6f8356932d285b94b68961b275bbcb75bb5a48b7216d42d885ae8ef85cc5764b7d07d8d6e32da097ac7c586cb7c96f80d6ec2dd4ed6f72dec5b88b6996d22bd656,0x182b98edab0f06b91163c2e2c5c09db57212e405c7cb8f171d2e385c6d1fd71a2e3259c8b3817182e2e5c58b2c163b2c385bfc0ce17152e281c10b8997122dfe5120ce07042bb8532af01ab8897100cf262e1e587035c38b868adc2e185c2cb0e970a2e125c20b839df5c18b8296712cde5c10b8197022cae58e8b0e96ff07c7,0x92972307d53126245c64b8287052bba6ae7e5cecb9f173d2e785cecad495982a6053c098892d52c90b88b9d06b9c97382e6e5cd8b9a96352c3c6ae685cccb9917312e605cbcb97172d2e585cacb9517292e505c9defd7262e4a59ccb1a97182e2e5c48b88970b2e085c0cb80134833a59ccd58f0af017242e461ad4c5a2c9e56,0x5d30ba11ab7817272e0e5cf0ba586b10174a2e925c98b8d17062bbc57e35880ba41a1f1ae8e5d18ba2974476b7817432e845d04ba01ab]) (by decide+kernel)
def s11d6_92:=s11s 40 [0x8b788717c3e4717c00ea06d007871b400eb07d003bd1f420c00e3e809c38fa0071634801c58da0010e36801c88fa0072a3cb40038f2d000e3eac1e80585d1cb0ba0072c3e801c10f8007043e801c4727d600071f400e507c003941f400e0d13d867801c7b0038784f60075035803c38d600f0e3d801d60f60077a3d841801c7b,0x382be5f1c2be5f1c39a5f04d871bce361c7dc43]
set_option maxHeartbeats 0 in
theorem s11l6_92:s11L6 s11d6_92:=s11g6 (s11h 354 5915 [0x5629b6abae83eefaebc5d741f57eba3973e3575c2bf5d18bad9abad173d2e605c847e2a75d64bac17572e8a4eb97972e2e40272efa72a7e28d7552e985d24ba23b57ebab172d2e565c886229c0ab8f8667f3272364019e0e0c4e555fae585c78baa972a1495d503532ba997522ea25d0cb9487b68d7502a95d3cb94174e2e9a1,0x14263854aa55e04bc03b4922a7c0104553d5a6d2a75dfc552aee65d7cd5df8bbe977c2ef65de8bbca3faef05ddcbbb0e2539957752ee85dcc532956a6e2aeba2848bb917712ee05d747bf8a120ed877d76f769c67c2edc37153aeda0b94bb6176b1b6abb517692ed05d9cbb317653bebb217632ec438d4e755d84bb0175f14ea,0xb97631b0abd303eafd7a50d7a476bd197a235bcaf425e80bcf979e2f045e001f5dd8bb113af3a5e70bcd97972f345e64bcc17973d6b162a62e4b5c7be8adf275e58bca97942f263954da55e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc2bdfaf085e0cbc10e1539557752ee85dc0bb7976b2ec25d80baf0f81,0x769d84af6e5ed8bda97b02f425e24bbe1a9d7af3495e9cbda17882f665ec8bbd97ae2f406f2bc397672f625ec0bd797ae75924157862f025dfcf52a6325de8bb8976d2ecc77d4e55eb4afd7aa2f3a1af345e14bbc97653be5700ce55eb0bce0e4533557ab2bf5e64bc217782ec83df8bd51798769cd855ea49d7a82f4e5e0cbb,0x6ae825d0054a8d3754d957ba2f7c5ef035ef4bde1bcaf761b24d4e146bdd3b6b795ee436af705e8c35e38bc693aefc5da8eff6afd7a21c0aafd78c2f165df4bb48f822f625ea0bc51768]) (by decide+kernel)
def s11d6_93:=s11s 40 [0x2eec1c5f0e11c5f1c88e5f37b1c5f1bb1c5b33d1c5f1c50344ee19e38a1dc7142c6f0438a1bc71454774038a1dc2b4713c2b4714378698e286f7438be3163f18b1c5f18b285f1c1365f043a51bc714947d0b91c4f0c91c5b0c91c5f1c37e5f3838344ee7033c71dce0e2c6f380871bc7702f9c1ca8ee7100e3b9c1c50fa2be3f,0x710b97c70e097c1201c6b688071ef60e]
set_option maxHeartbeats 0 in
theorem s11l6_93:s11L6 s11d6_93:=s11g6 (s11h 145 6079 [0x6676a8da62333894566762b4da2d6991cada7bd6a38988e26369d6aaeaada755adb680825754885a75531f0bc8ad5715b5b442ed3c2a3651e253895185398a40bf34615b6bc4a35b5e1518f6d145542863c2a41294da41a9cda6f2a4c263337d5669fa89beaa7a8ce0559b44e056acd6b5a9aa412d1aa98e16d6615befddd851,0x4796695e0577d5575b99d919a4d84569bc2a23359e4a27c19de5169e0a2315b5ed5ee5e349b5]) (by decide+kernel)
def s11d6_94:=s11s 40 [0x37e60438db9810e37821c3126f1210438de3866cbe2a638bf98717730e2f8908e2f8e0a9447b1c88b1bc10e446b043911ec10e446f0b11c4f0b11c88de21a3911bdc0e2f8e38fc71c717c71d117c704b97c722547b0cd1c5d0cd1c5f1c3065f683888cde112389ed022471bda0e2c6f680871bda0e447b1dc8be42e3f6842e5f,0x4389e0870cd9bc54c10e37821db8da0876e]
set_option maxHeartbeats 0 in
theorem s11l6_94:s11L6 s11d6_94:=s11g6 (s11h 160 6047 [0x25fe8354957ed2fee2ad5b4f64d51151afe644557f22ff22b153b55fe0bfb95355ea4bfb19455fd4a9aafe85fccbf917f115de5fc0d6514f8432aabf293afde1b57ee1d0a13b99755e94bf397eb15aada795c666146bf597a42fcc29afd400e8bf691155fb0735fa4bf58ae54f557ea2fd255152687b8ae2332abf417e72fcc1,0x5b4f2ba81341804222a88ab0126028bff180915ce6008c7ab010601c542b0062a15803300c6015db08baf5ff454ab008600cafd3cae6300064158451952ac01bb4feb0049795d4600457518000ebff97fa2bf4f4e5729915ed5fa7f72f44546bd517f8222abf617fe2ffa4e955251c2cc92aff85fec532aff25fd4bfa0ae92fe,0x1115611]) (by decide+kernel)
def s11d6_95:=s11s 40 [0x2813d3f0013b507e00a0a1f8028947e380141f8036507e5030bc0140c3e005030fc0140a3d005028fc0142a39f92c40283f00085e017941e805e507e00266a0fc00f2837a8b05f9ca0be0012837805030fa0140a3da8085e00a021f98282f3000a0fc0151cbe96200be00217ca1c717c71ed97c42c717f90c7ef9e3f3dd1c5f,0x50a8fcd00283f0040a0fca05178]
set_option maxHeartbeats 0 in
theorem s11l6_95:s11L6 s11d6_95:=s11g6 (s11h 320 5650 [0x10606c87f0af1010c60703f59821349c53040606cc0e175d2dfe6040c072bf811402145fc2fb303eb73717dd81e67ee7b03a6070c0d88af01121fadd60686c2b0326060c0bbdd816676054c0a3ac09bac0902f415e66044134981074bd38ac07bac07180d04d222bc5809bded75c27ac285d6c9e36dac06180b00784f5d68131,0x5ecf60b8b2c03762cee0e48b3b96582c845875d1fb0457982d305860acc1507eb7bb04ccec1307eb16f460a45bc008a011201b1d60a1d609deeb3b0af2304c02140363ac12965705e6ce17d876074c09112816fe60344e30090224e2df804787361582430463715822224c2df4c07a9c50238eec10181821fe2bd025609c401,0xeb37bab3b33b0a0613cc27184d3098612cc1e183d2cee606c87f1826773ac8259c41ec251845307859c41c9161c30926120c23984630786114b2c181c3088610cc21184177dd61c2c741fac88e1dd840307e60f8c1e983c2c740dd8c1dbac1d18392c821d838302060d86e2f58370ec1b2d2560d4c071834306660c8c1898303,0x630e461c4c38186f30dc5d8825f0df61b4c34986c097a61acc351869307a6114b2b963630d077619cc33186530c8618dd595d1eb1b3deb87b0c461841f5d9f6180c2a041530beeb06c6144c2f185d4bf5c181f9185c7585b4bec1b185a30b26160c2b9705078ed7ec29985607700f6154c2a1853307a6114b3b166f30a461451,0x2230ec61d4bb184bf30e8eb0e657d83]) (by decide+kernel)
def s11d6_96:=s11s 40 [0xfb00078dec2c17d87a2f841b02fb09c5f6000b1bd800046f600191ed800487d600061f5800147b600021f81282728445e40a0bca0a179b282f00505e00a0344fc19e0141f80281e13f005140dc79413801e506e007941f94582f005160fc0147a3f04180507e9ca0bc027283f00501527e00a0b1b8002506e000941f8028447e,0x185027b00140dec0f13d81e2]
set_option maxHeartbeats 0 in
theorem s11l6_96:s11L6 s11d6_96:=s11g6 (s11h 341 6263 [0xaa893b8c88e3b32722b5ad673a9cb98938247ad24d48aeec8f5756526ce4e48da91ea494de7932126653c989552c65ccb097b312523560d694d59d515340224cbf2b5c097335e6bb4ddc566e3b32530e5ddb487b698728e2a3aae42e78afab7f24a457d5f29657cbc94595c151305326d4a1fea73d77aeef1f989801ec292b2b,0x3119c297b56d48d098954467565ec567c663ca7675e75f84eacbd8ab872d262153789f09b73129a64f5f78c173c60b27accab452e7f47aeb1d6b5d7e84c77b26673ea7d3252526acbbce90f9d356534565173c267a7a3d49bd22f12d4ca4d59bb3d3b33a69cce9ab29a2b28ba6754900a894384f6b9993d29e584cf9ad29aab2,0x96e549253125caa2522e05d1ebf43311592d2849a9892d1561980b49124a220504cf744df006824957ef889b2e920a21978b48120a1950b472a4b9e2583ab0ca41bc165a308d512bc51aad6930be823b8a05e8ad657d84ae138bd4fd86228ed7a3596329617b9e2b0be857dba3d89852b65ed519c397b95de331ed24e64c9be1,0x14dd4d909772921f9e6a453fe86642d2d9e667a2192b8c51e98656ea7e4a4b4015]) (by decide+kernel)
def s11d6_97:=s11s 40 [0x1e12f84a04f001281bcf04279e085f007821bc2582f84f45f083085f9c10be0021637800410de10517c20c2f800830fa0020a3d8011d2f8a7802f8008b8f600f11c9bec11c97e711c97c0022393780184727d00288e4f6108e4bc00211c9f8c6c013df54017d95c017d8001ef378758027b00eb006f0068a5f195005f603c25f,0x29e10be107d4be11717c2562f84]
set_option maxHeartbeats 0 in
theorem s11l6_97:s11L6 s11d6_97:=s11g6 (s11h 296 1251 [0x8dfab1a019e50595ce6ab1aa633d9ec6698cb0cfc3c9cc0a98d477ac6998ce67cf4a3408f29302263496ec6895ec683dd8d076b8818cf319ceb19a1dffb198632cc5d98b767ac92edf2f58c61bb1802eaf62c89ec59170e2d962c0e26785604c8950b8275be562e8c5b18b02e96068c6518c5309eb18e6305d652c0cabb7cbd1,0xd2582022022bf03f489c431c82860c7198e231c2572c703ad22c058133e56dbeac6fbac0d910015f21fa1df58de30381fb0c6c3ad6374c6e0b90deea1b04f2c0f934431b6636841dba9ba14cb1b260785c198d8747634cdf2b1901a10795989e0ec6b98d2319860d8ffd8d131866238eec6a93f1a00c6b0f2a3100ed38cfe59d,0x54f8a7b134725c463bcc772ba260440c8958f8517202bfc5c20a1912b21b30f32e7aac6e95372bc7ea31b21dc889586cb37cac5733ebb1da44bc5c7bbd6378c6998ae303a44b85c707ed138c63b0c7598ea2f94d31d44b45c698dc28963a5d63a0aa018cf512c1718608caa58e731b4eaee26728810afd0fac7318e431ca6354,0x2a80633d55049a518f731ee639cc7b0a1a358f5758f431e62bd8c7033c5ed8f2758f131e07b558df22642e48c06abe7f553f26904410580095a3caa9bb98db3b87b15e6f3d62bc8988b910fac06bade58de2e26]) (by decide+kernel)
def s11d6_98:=s11s 40 [0x87e0830bc0020c3e000830fc0020a3d000828fc01a2421f80046873f0011d087e00107dcfc29e0021f80041f53f0008b8f40022e3f008c10fc002563f007810fc10344be19e10be102a4be10b13c1042782085f0888be11517da042fa0085f0827a5f13b085f0850be12517ce042fb6085f689085f08d0e5f11d085f083ee5f,0x10a1f8004947e380021f8036]
set_option maxHeartbeats 0 in
theorem s11l6_98:s11L6 s11d6_98:=s11g6 (s11h 379 6377 [0xfd6450c8984b113224eb22222c858408ad3220643dd6438c86990c161ee91622c1cc85859311566428c84bb9f5d908743f3ebb20e0fef4aa9a71906320a63ac18499047473b0600640c39219023202eb2000c1dde99534d0e740bfcc7f860e0e3863f8c7ebb5f3f3ebf58ed31f863ecc7d3a754d2c25a134c758f931f263e1d1,0x2f93248648d4928d423f50eaaf6be7d76489d6484c90191f323ccfeb23aaec8e191b116e2c342562bb234ebbb2226435d22a6a822d8586073d061c37770f12c02563bd69c52bd2afe4a9a992e4116a22cc44f0f8716162c2457b8a1b323264615c73c0d9c0c340d423f63d802c889e322e64582bb93f12bd9e45a0b0a576454e,0x94c329665299e9a2994932902e17a5d2feeaca39946328a5390ca21943768bd72b2846504ca0193f327c64f4c9e193032761fac662b27464e4c9c193701140224c9b0b87170a64d445787dc326864ccc9919313260f71f70c97b3d92e325a021457d192c3256cf64a83af07ec4e6a79f1785eb25264a19d92767b24c649417d8,0x995932b49d14cf564c088033c392550b3c2b2d865accb199594f0b9ecd565a8cb4996832ce6598cb2996432b2658d49a99cacb1196132c0657d9e1bb2cd5abd48af0fd86578cae995c32b66568cacaaf5f765619ecab9956550b5f3fbb62b2aadf5595467d7eb2a66548ca89950329ecf4b685c2974bd4a94ca71246329a32d5,0x6640cc7998e331a66319ecc58b852e9597333146624cc4198732f0741598667b30a6610cc18b8565d45d2b3046604cc0197f32fc65dce8ab2fa65f0cbd997a32f265e0cbb995a32c69cd67a564ec45801a51fa8aecbb197532e865cc17427a5cf9cd4bff41a1040865c8cb8997032de65b8cb6]) (by decide+kernel)
def s11d6_99:=s11s 40 [0x3978474217820fb97853c217820fa97822e2f04ac5e0010344fc19e0021f820f09780041e13f04a04e001281b8f04271e085e007821b801e087e0960bc002583f04f45e0013d1f820c217820c0043f4e085e013821f80040a93f000858dc0010437000410fc002223f0008a8fcd00043f004010fc10517800413d3f0013b087e,0x4945e3810bcd82179a242178234]
set_option maxHeartbeats 0 in
theorem s11l6_99:s11L6 s11d6_99:=s11g6 (s11h 571 6545 [0xb29e612e4b5b40aa1aac968d73ebad6b2d27a77ca79bb3466ecef99456525c1d7a4caa2045b36b9eb5a29d52924579f5664cd59cf3252dfeaa12b44a48aa202af9e8256b5e78b12ac5aa7915ad65263d51cf15afca6258055af66b8d156b5ad6b892ee7465d9d4a180ebc15d75ad6bcfced42e86b8b5ffa50a84b867d75e7d71,0x1cf6d56e4ab95694bc9d94d2da6bce49eb2402cd2b64a928a4f2950a896abb6abf312f53654c897e0ee1c26d487e412e5d4b6825d85793fb3ca5b35cf1e8d7199b5ca4a4c4ad3cb695ec9ef3302d80aa22ac9d544b19e2b69144e75a78ca99cd2a22d768d4a733f99794f30644bf25912f5226ace290fc94e43b810aa47af44b,0xb6d2f4b9544c4e32b8eae62e7adc4c098f33e444c1689e13d27dc8916a472932ae1adaeb98a948a55a95ca59ae78d728645aa984a652a260440c0d30cd534949592c8c5b556be7968a897b27f33927e48b52354965cf715482522148252356765b5955557594b5544b95f3c8c5492aa5e4cb95e78d77054ecad6b5ace64e5b05,0x1ee50d071707ebcf1aeb5ad602c0717160a2c0c35fc3f5af3834e15d89f5e78d75ad6b0c0c1810416e0aec2fe9fcf5d7cf5d75af3c945b754bc544c8e52ad75fb9f5c90571d744aa9eb9983322684ea9e53da7ec91ca4e2e68a53a95ca58a96ca63299ca8823a68a9aca4ad04c1679292b28a52c922a4e2910a472910a48acf8,0xbf1287e41232c67ab1c70b55e82ab5873ebf73d6bafd5ad6b5e78d712e49652a6252c11d942b491c91d84fd80afa93599593b25644ba2d6b2126a579e35c4ba6cd351259122b49a79a488e4812e4566bae6625d8563b194dc0afa7eb14b02c2625e169359ad65359afb5c4bc0aa402922455951223911c7025d96b5ace751fb,0xb0110be997941d7b555132275c8e765e78d70f1d73138d4bf5f6543b81391e88e48aeb6987e4592ea802c8aa2b0114131054b49accf95e9d471c9fac14f2fa6dc8e74594d26bae20a966a297]) (by decide+kernel)
def s11d6_100:=s11s 40 [0x48a3d801458d60051637800428d60010a3d800428de0110a3d8014a8f6d000a3d804028f60060a3c801828fa0060a3d80a44f014851bc21c00a378030570060be00c0a3b8023b2fa600574c00be9800a3b801572f807c5f081a25e0cf085e081525e08589c0821381042f04445e08a8bcd021790042f0413d2f09d842f04285e,0x10628bf38517c005]
set_option maxHeartbeats 0 in
theorem s11l6_100:s11L6 s11d6_100:=s11g6 (s11h 535 6664 [0x763354a688c4589aa435466a80d4f9aa23542ae2601aa0097e6a7cd469a7312aad4f0865e095a583472eb53a6a70455b3da9b35346a65936a61daed4b9a96352acf6a50d49abb5246a44d481a8f351c6a34d409a8034e469a8d241a3135186a2d9ed452b877069a8d449a88350e7594c49996a184aa878e69c8d428fd835081,0x1abf67b57cae25e9aa0097c6aa4d5e9abc35767594dc9c96ae9d25ab90eca6ae0d0c1ab7356c00f8d5a9ab435666aa0d4f9a8e34e8d139e2b4b268e8d1208b25712f8d5404bd353e6ac849afd9d995ab175ab0115acf6abcd572bb55a6aa025f9aac355600f4d551aa909806aa4d541aa23542593c25d856a9da673d56a98d0e,0x350669dcd3708e5c939c2b4b66928d1e9a3334501d8445b3ad0b0fda0e7a13059ed609ab535546a8cd669acc67b51e6a08d3b1a6d11eb9673cbb4b9cae76ad659aca34b46924d1e1a321436689cd128760116a22ccd649ac85706a0d0a8fd90e786b1cd63334e74ad62b3da2611686b10d61abb5846b04d5a1ab335526a80d60,0x2d7586d753c156ba4de72d22b5d06b9dd9afc0adb5cce92d2a97ef66bae2bbb5ca6b90d719ae274316250bee58a9a9234f2cf6974d1fbad709ae035be6b78d6e9adc576b6cd6d1ad935b06a44d3c1ad735ac6b54d6a33da5c347c6b4cd692be7e39cdd5a29116e1304d689ad0359ed9b59ced76b08d5b9ab635586aacd521a90,0x1b6c18d829aff36086c0ded2b606f615bb64b154994368342ae72fbd106162e6c08d809b0074aad7f9afe6e96895afd0dafc77ead7d9bbe5a356be8d7cbb45f6147c24bf7b45de175f6be0d7b9af035ec6bd4d7a06d799af235d86bc5f12b5e2f7d7e056f192c952750d64e7aa20a2c59aff50ad781aef35dc6bb4d763e45e5,0x1201c1aff0db17362c6e9900ecd7f3c356c54cfab5d86c50d898af57315ad861b0b35f66ba43f41ae272abe62b6246c44572b96aded3b6066bc5e2a8db1014aae1afd4ad878ddb0e6bdb0d74bf6dd52582a4aa1b91cd5441c58c35e3ec95b0c375cb40ad7d1ae877a251f64ad859bb25dcbb5f26b9c9db0a3612b7b6106c1cd8,0x69fd32b63ef7f7db0036386b61c6bbdd42e39ec95ad8f3ad890ac57255af535dc57ed721b1b0db120f24bbb60c6bd1d12f64ad869b1d36381b622f5172c95aa92286f07295afc35d44f57b636fb57cf51fa4d71879a7a36c45e7ae796755b0535e657b6346795b190db1835dad]) (by decide+kernel)
def s11d6_101:=s11s 40 [0xc3e801928fa7000c3e806c30fa0029cbe009a4be1f600be005b4be03017c00a0d13d86780147b0028784f60055035803c28d600f0a3d801560f60057a3d84180147b013851ec014147b380051ec052146b0870028d600c0a39803028f69800a39a60028f60061451ec03e2d807c28f600550379e144f007851bc5582f8af45f,0xcf45f083185f9c30be0061637800430de00a]
set_option maxHeartbeats 0 in
theorem s11l6_101:s11L6 s11d6_101:=s11g6 (s11h 239 5731 [0x88d939b2a35d2657cc209b290db27109772d6c84d941b274090f85446c98d929ae20546e938a6360c109ad921b2336446c85eed6c50caf1ddb0a35f04e9fd31f5b0d36346c5436c4173ed10816366c24d811afd1bb5d66b989eaf59985ee63f51ae50fa6d8993cb2ba6100d841af72bdb1d361e6daf0278c7ddb2000686c04d1,0x1e366c6cd5d6c50cb4984975b265cc6d9a1b2d0db13362065a0cb318de31626120d959b2a174fe9b6368729e47ed364a1b2ce6cd0c239b330db1836646cc4d7699650db30362c6cbcd97196435fc6cb4c231b2c0d73f2e94893d36c30cb11844171b6486c6cd85996130861b6526ca0afdad9186d959afb32c06109f36c9cd6c,0x6cf4b3d13f6b3c9b43676cecb3c1b1276cbd03c6da1184b6826c44cbc985549961509db40367465e0ded3b67e65dcd9e224b0a66cf8d9e967a367865d8c2913b2ea5a45d2e01a967836766ce8b35197437db2e661445fab5703db3937a19218df674018d9c1ad9b996a5cdb]) (by decide+kernel)
def s11d6_102:=s11s 40 [0xd2f806d40de79b13c01e6c6f00d8b1bc0026c6f3801b1f4e006c770050be01b143b90c8fc010c97db10c97c005097c0622f80945f00da51f4007c97c00ca06d007861b400cb07d0033d1f420c00c3e809c30fa0061636800430da006223eb40030fa0029c61f43ec00c3e80237187d018061f400ca06f3c309e00f0c378cb05f,0x1c00a8ee700203b9c0050fa7004a3b801c]
set_option maxHeartbeats 0 in
theorem s11l6_102:s11L6 s11d6_102:=s11g6 (s11h 180 6980 [0xd6c5a732d50ad8f4b8b56902dcc6756db56da1f90bf56781cabd6cbca0bd93d5ccbb6b7ea9650ea74eea5dc5bf94b2717bfd5bed3ecd6465db54f935bb4bb3bf1526de5db5bf54b212bf5b695bb0b7d296402fda7ea9538f36ab2293acd4ed395920f9592ef3b094eec2878da4963c6997b9a7692c65d95be95621769d67b671,0x11cb5ba076aaca815adce3ad4ec501202369d8a3d197e5b544d83070bc7226889bbcbafce673eb39399bbea349dcf6676aebf11a4ced513b55a2733b5441517ead5cb522d33b56af5ead262d44cc5e29befb2ba8adaeb2df6a3]) (by decide+kernel)
def s11d6_103:=s11s 40 [0xa06f007a51bc04a2c6f000a51bc014947d005251dc2e4013c2e404a3796780946f3800be3b23f003b25f1d9945f0017e5f001925f00d8be006fcbe7000689dce067803b9c0140de7001e3780b05fd83f39b0be03617ce00f4773938ae7004e3b9c0058de700023780e05b380381ec0702f841802f800ff2d9c001fe7b001fe5f,0x745f00e8a1ec004d97c04a]
set_option maxHeartbeats 0 in
theorem s11l6_103:s11L6 s11d6_103:=s11g6 (s11h 280 6773 [0x7b36d66dcd9aa9eeb0f2b6da6d94db1b8c516de8dbc9b7836d86d90dbbb8c516dd8dba9b7436e66cfdfe29ecb0eab6e46dc4db01af2778c56dc0d2f1cdb7be4558800199b6e36da6db0db11b60367ee3149752fd5950db5b3c17f7db6b35da6ce89ba3b22ab6d46da4db41b672769eeb0f2a2686d98d769620276d94db228751,0xc6e14dae3a9fb6f4bb4f837e6fd2edf354bd5ffd43b84bf5e17abba979001219928f5b8437060120dc1332514fefb6fe6dd8db533253cd65f6e04dc01b7b36ea6da599a9e8adc09b7e3722ac82a5dafe3678ea6886de4de8c1c3fe3fc31436dc01bf32f0ea7aac3aadbf9b7e36e8cd14f65eb6fa6de0db71b6b36f8256c1899b,0x46f3053c95b871757b5066e3036e59d6e543e355a8237162edca1a8100846e4cdad1a80371e6e28dac80263724b76db9137202edc79b5d76d69fc79aaeca1f6a1d544e05e506d3f3adae9b8636d69f45db8535dafa15620078e6e386edc6addb8c37166db8a36b8ec042357856e2489b8bc937106e1dd2edcc54f458795b6b70,0x373e6e79d2eb2a9adce9b9c37366e68d9d1b40718a452bbcad431b993730f2d5ffb72e44e85e5975544ec33c565fb710eb72]) (by decide+kernel)
def s11d6_104:=s11s 40 [0xc004297c007097c02a597cdf4017c014696c014697c016696c016697c01b797c022397cdec017c03f497c00de97c019e97c0140d13b867802877005281bcf1427803c50de53d15c014f4770138a1dc0142c6f0008a1bc01454770080a1dc005693c0056943786980286f0cd1f800cd2f866942f80f85b01f0be03e143d80745b,0x18d2fa018d2f80545f008151e]
set_option maxHeartbeats 0 in
theorem s11l6_104:s11L6 s11d6_104:=s11g6 (s11h 244 3019 [0x83041130be44f05e69a8b37526e65d6ed0dd99a8a33e5edfb7506e600242dfb7b6fcdfa5dab57198b5bf6ec8dd89b6e4cdaf1bb0375e6eb8dd69ad44998a320a1038c2f113a37586dbab3754e975f80d4418a9350e6ea4dd41b5e35fc6e9cdd31ba537486e8cdd11b9b3608eb68059ecdd096ed359f0331263ac205185d37401,0xfefb7646e9dd6f18ddc1b5836b06f14de21b81373e6f00db31e6e05d976f0cdd89ba6377e6eccdbf1b9e37846f04cc71b7e374a6f00cc6986036d6eb7486efcddd16ef352067edfb7566e74ddf3adde9bbc351e6ea8dce0bb7766ee8b771a8e37366ee4ddc1bb7351a62a8dcd16551bb6584f6dbb6376a2ed96174b35186630c,0x1bd337a46f44de83b6698c36165535bcf75b00e025f9660353eeb6de73b6a78c558bf565535b2ec84bac85108a35362e0211bcd3534edbcc17664cc3106de58babf4f6a645fb6648c309bca0fa32ecfe06c84113d352e2ed4b0bb599107f53976b52ae974fd641cd493ade49bc8378e6a45d6f04cc819fb7]) (by decide+kernel)
def s11d6_105:=s11s 40 [0x801832fb4004466f089004f6811200ded005037b40078df887ed3117da00f4776938aed004e3bb40058d6d001637b40008ded00223db400a8ee039175a00e47d01c8be003b4bad000769f4007697c00e097c020a06f3c809e00f2037804160ee10680ae1060101dc0202c6f000901bda00407b680101dc0222f804088ee31a3f,0xa297c515517c0202f801232f]
set_option maxHeartbeats 0 in
theorem s11l6_105:s11L6 s11d6_105:=s11g6 (s11h 276 7124 [0x8aa4ad6b48164507f136956f1428adf6d3c956b18b571f2ef6a2b2b156450d7ca353f557c6d952d342c9bab32531da9beb64d052f3964266829398f1449cc78bbbaca9595593698ad7fe47a6b38dd5b1698070ed39537c56610acd38514e1452629ba89802fd5ab04e2f7334e172c5e8ada62767acf68848b4c19aa936f6cb51,0x482984af312e01d8b4a195e892fa9b8ecdbefad164cbfc9ca169e591eab3292bd0a5e5e8ae666649f5127944664257a04b4bcbadcc038174a2d89493127e4660a80744125b015a59656f95132dcb2ac03b3cf665e4bf55e74acaad6b00ed13252bce1545555403b0a76c667daa8bd15ad6533926faacc4925786544285a73ab7,0x16b59502d5e9931af46ad8f66a7ab3184bd1b8fb5950d59140220e0cbdc1550b33682564af4a5994b80765dbb601d8b9f8a9e7e2ade45956605c1544cc740a8858b5024c56601d8f4aa95e90b2a8fdf49b65e514af4698155f100ec]) (by decide+kernel)
def s11d6_106:=s11s 40 [0xcd97c54c017c006297c06e2f801212f804540de79113c01e446f45e8ae0117a3b809c88ee0111637800488de002c49e002c511bc434022378648fc325117c0742e80e85f01d111f40382e80705f00e111f4004b97c02aa06f007951bec2a2b80b0a8ee1060151dc02a2c6b00a8b1bc002546f008951ec02254776800be28a3f,0x66046f0008624de0048411bc0]
set_option maxHeartbeats 0 in
theorem s11l6_106:s11L6 s11d6_106:=s11g6 (s11h 276 7197 [0x9855dd575e56ac3ff1ee38a5a89b49a79d5402212900e07300e13b293999ad04ac66bd42735ed148f59990943223331d5b4af4e9cd56541095b7b64c45ed7059c971651339d928076553f321234304464403824d4cae0ad31580705b9526b7a807018f22b72894e349700ec732ad20591425f1a69528ad0cb40386492f170e51,0xa30aaef37e01d9e64a4634acca161160cb4c8c9bb625d2b54f57a56ab7a1845a1d73051345e5aa21c2d50c2af6664e56c22bbcb9bf00ed132526ffbeb4dfadb59b9812bedabfad02b94a89a0f11510d16a615ee4d5fd78e560156ee4fd55ad64a6dca36ab323a61aade69196795d2544cf778a8860b522fb5115a8caade69157,0x5958af15bd8c42bbe72a888b3c54fd5e5ad33b54fcb5a0f73954440c52972e01d98b51f747abb97eb47db18a5d6d2e3ee74a873167472bbcdffbfb32d3d14d156f52c84996a66566539a64b462996ab32971a993939c4ccd5333a257452996a4a7548d14be729babd25229657a]) (by decide+kernel)
def s11d6_107:=s11s 40 [0xc6f0839c570839c5f0830138ee027583b80f45f9de8be6f200be01534be6fe00be00994ba00994be006bcba006bcbe00b24be02c1637fa2c4f01e8b1bc20cb13c20c01637809c58df685e02d13c0022782b04f000ac1bc002f46f0830008df38113c04e046f000866cde2a60011bc3145e003149e083149e0010629bc002dc6f,0x4ea06f3d389e7a717c01e9]
set_option maxHeartbeats 0 in
theorem s11l6_107:s11L6 s11d6_107:=s11g6 (s11h 357 5718 [0xc58359a6dc6138c02ee2b803b35987118e121bff37b86ef0dbb9b4736826c34d343d6f15443c5aa834638be7179af6c34eee2e86e2e1c5b38b47164da39b4636826d18bd599c533886394c5e187d30f877444c5ab8bf46e2c1c57763714c8890b563bb8a4376f5e5db0d73ec8b9c560fb670cc3d827d1adee6b2ce2a9c54763d,0x9cb33946398c5f18823102ea22e2d786ed84f5ed868bf426ee44c1305c12b09fb10027105ad1c25363a5be488a8b5938e071bce371c6d38d871ace339b1d38b86724c3f9b9c38d470d0e349c6838ce716cce41c6236d87198e2d1bf638ca7190ce39c0138047180e309b7836f26c70b7c1c6322282d60e311b1c38b26718c3f1,0xf781fdc7f0ee3f3df71ecdb69c2837ee5ebce3ebace69c7c38e471ece038038369c5eb8ce6188338e271e8e3c9c7838ee711ce131c0337ba5998ddf1b9636f46d6c9eda49b422ccc57bccc4a1cb76ab8ec71d488c111616be2d704ae034875c7438e671c8e389c27380a6c6cb331b1b2bdb4936906d08da41b1b2f5a5eb0b7d1,0x20e439c8636e66fe0ce91887390a6df8ce9988836d6eb74870d801a1b7e30626df8db5ba5dc8476e05639cc111ad10070720cd680bb7b6744c431396c81f6d6b3cd8f0bb3a062149cb632bf6c789d9fb7591a16c47200e1497b1339e6210dce9c3575c8238e87204e241bbf1bf6edf80687200e0417b0339c6c601c1c7300666,0x1c8800686754c451c993930725cdc09c852bdc4938146b98da79bc036f66e00d96974c23eae42113e17bc725801a1c85390e6cb4cea1889392a7250e499c92392271ece311c9036dc723cdf89c8e391a7230e459c8a391272]) (by decide+kernel)
def s11d6_108:=s11s 40 [0x1bc03ab07b00e2c1f400ff97800ffd83f00ec5e01d8be03b583f7aa04f01ea81bc01ef46fb1e8af63d17c058f47700cb25fe03fe43f0e71f041803573789b802784189b8037841d02784180a06f0830078de10760be10603d1dc20c0703d84180e47d001ce5e083001ce7e001ce5f0035a5e0830035a7e0138be6f23f9c3c25f,0x7ac17c01eb06f197004f1970160de52e02c]
set_option maxHeartbeats 0 in
theorem s11l6_108:s11L6 s11d6_108:=s11g6 (s11h 362 7322 [0x7df531569baa82a5e2dbebd529569fa8a2939ecca4da6befacb75141235323368afbeb010c2b3432ba634af8ac62ac0ab42ac0abe2af665d39d1cf550028a016b2f2beb0601550026c914017be2f1dd37129db9897b2b9afbaaeb9d5755cd57b22e9acfef45646569ba18301cd31560bcc4705c485905fe8fa8c203fe5300d0b,0xbc8f7d35361567939ea0198d85687f36d5662304af6579567553742df66d3cbcea64e7b6d297f7cba4d84abd8c54f63157505b6b71afa8bfd2b11a45085f0927efa8989dcca49b9b715a601a26601989253717261ffa6564cca6ea3923a2822f80bf7d26ca54452fd767db89588c0a70aca47df50d4be5c9969b854539523262,0xbdb175267f44a4b06460d83d5a68815ac849996e74e8967d5b0561158c561159f55ed4ba8b3d34c26f81eb0484514b7ffd2f2c9a63f65137cc12114517c6199b06460d8b272befe92e95075525514317c4f7c948cdfa7b7e9bbae63806899929b8d589054c0345c8abe644e195a50a249a8ad7cac0340b495db4ac4791852195,0xf7fe68e6e4b5ab7d2b1264f29da952af32126ed9757b5ca9ed72aea8bb96fb5fd558c4312445185f20ccac0b77ab13ae8cd27332b2b029a96ef0562705fdf29acfa5a44d4de4ac4d169d2f4e6f32922626f256260b29547a932326e36edf0969d7dd8c5cec62b4ea]) (by decide+kernel)
def s11d6_109:=s11s 40 [0x3332f802872f803db2f9b48fc01b497ca747e53a00be00494b600494be33e00b633e00be0051cba0051cbe21600ba21600be7ba00be01facbecb600be00fecbc0096cbc0096cbe00f13c01e4b337a22803c6f0037678de0331e37803cfae6f5490078de012ccbe88a00bea9200bee87ee07fd87dd87e3c360be02c50379eb04f,0x3292f803632f80]
set_option maxHeartbeats 0 in
theorem s11l6_109:s11L6 s11d6_109:=s11g6 (s11h 309 7373 [0xce82856adfe4e60b746192855664324a321aff80d40d298a58a56b953442dfa3f1ce751ce9143a1d00e741ce70356c722e937f8c8abfe7e38f8916e628743a006d0069206aca6ab9cc7394e721cd57bff36ee656251efa4ea4aaf5cd429aa564a353a559a55d548a38be53599324a5ce339c44bd5ce1136ae6f1cd92a76734cb,0x56d0500d0e732d1573956ece7a5d985f76617b5d619fd73906ed24bb32a9eccaf6babb3fa8a49ced7479e271914917ce5355acacb24f57acb25884c1a1833301a0c94c4f09c616ea6d36a2a9abd53555ede4bfbf6aaf53ed655964af5d596ba8fefa864a57b9d80c95df816d952e5fdf7136d297efc2ae758a05bd2502b6d59e,0x9b41954b5edf35b317ad513a0c5100381773d09ed452ce798038177d17a9e01d8bb6d73c85f51f55b357ae5139cc5093cb80767d95b7dd6ce5ebd44e6314045345f48b80845317b6808441d54c56bf0a6e5fbdb5b01205dcf139e0ed9654f7e56cf5ec144e5313e45305f41becbb9de73b8cb2aeb67e94bf64a274914b17d4ec,0x1b2fd4f7b57a5dee56dbd7bd4bb9fa73f0bae1f05eb15055529514f17da00d1efa7f65fb2573ec01a2ca56291d6f65edfdf2ee7d13dcf939f073dc2749cf6229c2fb1ef9773bddb9eaed96ac51]) (by decide+kernel)
def s11d6_110:=s11s 40 [0x765f3757c5f7c96e5f60f8bef828cbef851637827c28def860a3ebe1828f6292ecbe96e28bf49f13e93e2fd27c28de10ef89e10ef851bdf2b797cc3e2b987c5f30f851ddf11d97d33e2ba67c5f4cf851ddf0ab97c10a289378c145127d3051257305125f7c5125e65f144f47b145747b145f4071457407145f00caa5f653005f,0x7dc8e5f7dc8a5f7c6e65f7c9]
set_option maxHeartbeats 0 in
theorem s11l6_110:s11L6 s11d6_110:=s11g6 (s11h 245 6309 [0x3a289515b214cead744cef2a2ba2474448ab9d0d75d083a06740404a1d101e848fdd0c3a1eed3ba0474000499d0e3a1a74308ab1d05363742ce85009701246fbdd0435cff3a1202583742004a80913a0e7418dd7f6e829d045bbb976fb8dd033a046fadf71ba027400db9feeb7dc773fcd6cb806868182d9773f5db9fceb40a1,0xdd223a2a776c90d0a90e971b233a5a4e84df5dcbf0365357484e8a1b230ed94d5d2c3a5674a83ba5274a0e939b225bdbead5391138e0da41b43de16a9d263a4a3e305f79ae9213917bba467488e90a5556c89ef6ba40779555d1f3a3c7474e8e1d1b3a346c8533a8f5b54ba41ad03593a3274607c58bee375b5745ce8b3ddd15,0x3b8dddd3d3a4674f4eee9e1d3b271274e8e8b1b74e8e9c9ddd383a6ef77774d8e9a8bf3047a63803d1af3574a4e8e9ae40dd3413900de05f91d283a386b8ce9987bc3a10746cd711d323a6074b8e939d1a35d313a5a7491ee9eee1be1ae979d177bbb854874c0d9235a574bc1b983720cf8d17e268]) (by decide+kernel)
def s11d6_111:=s11s 40 [0xdfe4517e90c28a37981852b981852f9818514774c30a28ee30a2ae5f042971bc60a5c7da4b89e10eb89e61715cc2e2fa65c574cb8be30ab8bc262289f90515f20a2f85a8a2b85a8a2fbe0d12f867be2fbe0a92fbe2c4f04f89e09f17df222fbe545f68f8be81f17df09e97c4edf17df142fbe945f38f8bed9f17df0c2dbe185f,0x3924517]
set_option maxHeartbeats 0 in
theorem s11l6_111:s11L6 s11d6_111:=s11g6 (s11h 234 7486 [0x5ef1ee8d5b4563198f9068f725b56b2ffc1521dcccceaa6edf4bfe0c2a43bacee6ee6a67650a8021993f492b03281500f8f17fa2fec5fa163d281ad0f788fddfa5fe3dd621905de0c897f45f57dc5dc42b5097f2110c4982fb88c50cbbb62eebdfbdc5a2ee2a2442a72fa41f71e902ca5a15126255ad72e285b42fd9dadaef71,0x69c909c70d0af785aa68fbc53040dbeb201ab291dffbdab28adfab28ae126d31fa43131ef1732123bb84c382cc7e80f69ea7f31dd831fa2b628a553b9bb8eea594cd8fd15a1bb7f3213d7768a2b228a0b3188ee83080b291ab36fccc162d158144ed7c782447732ca26ebf865e6d1887fdc53eedd7f6b772ed1eec2b1b6331f4,0x1a78d6427543a60849acc76aca65ac80130096fb]) (by decide+kernel)
def s11d6_112:=s11s 40 [0x774c19e28ee9851637a60428dfc0517d32214774c2951dda2614774c8051dd3141477389851dd30c147d4c3051ecf84517d352146f0874c4f0874c28de98c15d3182fa63028ee0855c9e3055cbe6963f042855cde3050ab9f690ab93d30ab95d30ab97dfcc513f10a2de2145fe828ba69628be0861451bc61460a3e8c28c147b,0x26a4474d48519c21d311c21d30a33a6141a2]
set_option maxHeartbeats 0 in
theorem s11l6_112:s11L6 s11d6_112:=s11g6 (s11h 232 7546 [0xe84aa6938d3bf99b6715b78c574b2d4ca2db57362ac8c14e45ef552c2d5cd0ab23115d180e597cc6aad6ad04fb4eb1717b9085905fe7c80c0535662b2f2663931ed3ac92898b6b2e965c08de6da98ebe35acdb13d7c565a6bfb376c65dbc2462336f094f18f62d5f463dad586ec916c7dda60209c80d0c29f48c854839885461,0x6be368ab565b0acba4f3afda0ad28d4df5f12f226246664d4ae8b5b35568af0c093bf0d54d596c26e36d0cd10b652bbf2755bafb56db75f2d23b054466b308a7132d29e569e359900198acd7eab18c4eb956ccc46b7990968bceb95abd446f35894b13a263d3179f4c5e7d322d5ab2e084b75fd7da6e019bdf5adb5b4672514]) (by decide+kernel)
def s11d6_113:=s11s 40 [0x66f18288ecfa10e4764f3047657304765f4b9144f0c9145b0c9145f0ed145d663145f4c588e98111d3702ba61232ba618574c589e99115d3202ba628574cd8ae98617d30ae4f3ba6e4d14774c15228ee9851633a60428ce9810a3ba6e028ee1069851dd30c14754c3051cd30c14774c7c228ee9857259dcdd530a3ba67f51477,0x21cc0a379856f2f91d96278c23b2f821447]
set_option maxHeartbeats 0 in
theorem s11l6_113:s11L6 s11d6_113:=s11g6 (s11h 295 4841 [0xf3b9c58a8b241d6d3a38d7ddcd3b98772c376a8edc1d9735e46bc037728ed39dc93b9076dcecb1b003b8e7718d76e4ed91d952c926bc4d749d6c3a367714ee21dc335d276d837650e8d1dc23b8268ddc035d26bb7476d4b171dbf3b68764ce8c954b35dffbd4fa0ddbe3b7a4e38ed9938c272276f037f2edd8da577fef7460d1,0xeef1b777037760d7735f7789debeef09de035e0777cd7778df21be43bae6bb0ee99ddd35ddc36eeb16256beeed9aeed1af03b2c774c37764ebf9aeec16793bae7758eea9dd43ba6d7edeed89aed82dfafacb66bba4d7ddc73b326bd4d7a1d1d2cb6774437730ed306ee31dc035d45920c529816597cecc165e35e66ba8ee81dc,0x877cc5dae9006ef91df035d1f278ddf176ef81a6fddef746ef73b5a40d77b4ef63ddaef59dde3bb877a4ef41af535e86214c0f0c35d6bfafbbce596cd79962a3bd66f90ef31af26beef51be435e0777cd1bbca7764b2a1aef49de83bce7798eeb9dd63bca591cd78989530344ae83570dde43ba66aca86bc41ad9de300667788,0x165c35d906beb2e1aefe35fd7cdfbbf618fb4eb1317ca3bec77e8b2d9df13bf277b8efc3b4eb239df03bee3776203d7cdfb5ded0eefb1df43637618efa9def7bddec35df32cb47611afedb1bbe]) (by decide+kernel)
def s11d6_114:=s11s 40 [0x19cc021467300851dcc0ab077746051dcc0c1475303051ccc0c1477306e628ee6051cc9dc6a4c0a3b988011477a4608f48c15e918146708730470873028ce615bcae6050689dc33cc0a3b981458de6010a37984428ee6052a3bb43028ee6100a3bba145f305051dce181477303051f4c0c147b1a9145fa4609f48c17e918146f,0x60617c6a47e6394c51dcc7288a3b980a914773028b]
set_option maxHeartbeats 0 in
theorem s11l6_114:s11L6 s11d6_114:=s11g6 (s11h 281 7569 [0x8516f6bc261bb327848f081e0b4eaab309df63b307844f081e0f0de0e3c086bb2e780d49ad16a37834f061e0236925782cf009e0a0d3dab311e003b2ca515e090ddff3c1077f8b17962d3b2a781ceca1e060d3de0513aa77f429821a6e774dbc6f021e033c047804dd04af001dff3bfc6aa9c54009c992f32a9877f56f1ebe2d,0x27dea7d9a37894f1213943c384e489c89a13373b65e230d2ab3c446a420786c9751b597cf109e033c407804eff9dfe3c3ea61476f7878f0e9e1c3c36458c7c88c1214561b501af9b6f1fbd65e3c346c633a614f4f096acbe78654cab68b10c115be1af1ab2f1e182cba1ebe53a656dfe32db7acba1ebef0b9e167bde1536ded7,0x978f1c06f199e0b0de2d3c4ea59564a22c83050ecc165b51ab4b2bc6e78d8f1a96312c943328e75490aa3b7bc6878ccf10aa2578c837838f189e303b2e1bc5e7830d7881492bb2ca395e2e3c5a6bc347860eca964751eb4ba9a92195e2c3c5678a94babb28d72f149e28346f13a9756bc3e7864b131e263c3c552caa49e1d37b,0x1e412cf67900f1f9e3e3c7a78f0f1d85d26ff78e8df7a07e28b16f6b5e145bde132cbc78e56f6bc5cd7dd99518b6fe995]) (by decide+kernel)
def s11d6_115:=s11s 40 [0x21828db4860a35d21828de10e8851bc21c52a37843b4146f0874028de10e5051bc21ce0a378438c146d0871828d610e3051bd984515d984517d544515d544517c6ec516c6ec517c9945175ffc517cc05495cc16239804473008aee8c15cc09e95cc09d95cc04295cc0c2b983992b8d4982b98044f30a8aed0c15cc4a2b9c3057,0x34a428df4900a37d22828de7290a37d]
set_option maxHeartbeats 0 in
theorem s11l6_115:s11L6 s11d6_115:=s11g6 (s11h 314 865 [0xae7958f2a9e54218630a89cc139706c66bc74f7a2d228b8f289e4b38e0b7bca67948f241e442d0654049cd1e3b22ce3068f289c2e3c826bfc8b30c19385c6de3f3ca06a186793def7938f269e4c3c966de4a36006bc92306def459460c1e483c8e6de463bdef7bc8a6bc88765cf1f9b003c866bc8058b4f2103637bde3a12bc1,0x3cd879ad6f258036b836f35ead79a8da2dc30996f79a5ef79a0f339c2e3ccc70b8dbc946c00d7974d821e651854f7a2d830916f1fbdb7990f0b076ff7bcc66bcc479701b31e6136f2316557bde6035e5f3cbc7904f2e9e5c3c805924d81916b183c1b58d82dbde3f3cb66dab2a9b0306d47969ef79648b514e03cb06a92cf7bc,0x1b0b3cec4ef3a9b0b0ddb63b3674b8f3a1e73346b1a1b0b35e193b6a79c834fedb2ed74b034fef5f6ddfc176ba56d7ddfc3469fdb5d2a0d3fbebc2c2e9da9ef0a9dda8b88c292cbe6c6f38adef383def2f9b0622e030a16f86e01acbe7944f331e6f3cc47910f2f165e360a58c4f371e6d3cb279548b7916d1f28309c6128a2f,0x1a7bd107800d7808b309e013d0e4f1bbfe7a18f429dfe3c3476e49db0c3d087a0cd8606e981e823d0268d6343618ede1f3b744ef4016653cfe1bcfc7684dcb95da0652af3e86f3e1e7b1bb7df767d932acc27678f3d1e790dd9d3cf079dcece3b7860ed9]) (by decide+kernel)
def s11d6_116:=s11s 40 [0xc60b68a3d91b8c147b195851ef00c147b1889a28f6b0616d60a2dac1828f6302a451ec60a2c6b1828b1bc10c146b043051ec10c146f188851ec60a547b683051ed00c147b283051f460a947d383051f5b0c147d0a7145f144d25f0fb145f16d145fc028beb0617d60a2fd2444fa4809f48a13e93627d2184fa48851be90a546f,0x62278a3d8538c147b18289a4f61f63051e]
set_option maxHeartbeats 0 in
theorem s11l6_116:s11L6 s11d6_116:=s11g6 (s11h 221 7817 [0xe49eecadbc168c5a01d167b2dba398b4c455b709d66218aab6d856da272a956b322c4adb245d56d80b56645ccc3530953d895fb834f6acc400d56a6cc8a78cc355f8021bbaa61eee4b256adaeceabaad67376b219a3158f0d252827649a6ab0f1bed7c0a8b466d5b6dd78efaa462b6d4315a61904b8acca4f1890abbd2b48651,0xc6b92b5705c988d67f22a62d5b556f5a9935eb98f6b39856b5118ad6b0f16732d6d58f08a5848fdc93ca712a04a952ae6ab1a9ab19963c239633f24e3558d0b7293f24a5da998ab22adc8f98f9258b25e2adc658d1b1accea6ba9dcf5eb2b39150ded93f72712ac7ee2c2ab71327b311a75b843e3960c970baeaadc011adbe59,0x59a9d98ecfa66e4463b3119a9d9a]) (by decide+kernel)
def s11d6_117:=s11s 40 [0xbf145f1bf145f3828344ee7033c51dce0a2c6f380851bc3fc517ce0a5477388051dce14147d1cd145f383165f18b145f04d851bce36147d0a1145b0a1145f0f9145f1828b1b410c146d188851f5a0c147d0a71828fa1f63051f48dc60a3ee01828fab0617560a2eac1828fa3050689ec33c60a3d941828f67060a3da288c147b,0x15f285f15f145f042a51bca0a947d0b9144f0bf145b0]
set_option maxHeartbeats 0 in
theorem s11l6_117:s11L6 s11d6_117:=s11g6 (s11h 177 7854 [0x4f7b20d2014e75e71579a3d80d9d5ec73d8a2054e85e7576557b18bcc9ebf769d64b2f304ef62964c2f2e7b109dec3769dec23d8259ccf621ec33d847b04b1c1ec03d7e6ac78552ae5c4a773241294ea42296ca74aa16a75aa48ab21963c266a9eaaf8acfaac666f69c8353a956732e7c6bd7c5cf4f5e86b3a173c356752e761,0xb9f89ce69c615ecf17aa9ef6996830decb27f6f69079e5b2ed59546f689ed0356657b3c34f4fa256a14bfd321539a02097d834041357d73d9c5f599baa02af669ecc1495f55aa73457b349f5cad22011cbea1ba7abd982b2be9b4d501052fec95a157d267ed532de562f214aba51ec9258ba9abd965a55eca346f648d555a1c3,0x7b54f6a1a9e3512da4a65589c]) (by decide+kernel)
def s11d6_118:=s11s 40 [0xf2145d69c851f790a2fb40ed147d1c1145f68e8be802a451ed00a2c6f048051ac120147b048051bda20147b688051dd0221477402951ef60a2f8708a2f8a2a02f8a28a2fa238a2f9bd8a2f8de8a2d8de8a2f99e8a2f94141a2770cf2828ee5051637822828de5052a3ba02828ee15a289e15a5051bc34ca0a37fc145f09b145f,0x1a0448a37b41458ded010a37b44428f6d052a3b]
set_option maxHeartbeats 0 in
theorem s11l6_118:s11L6 s11d6_118:=s11g6 (s11h 188 7498 [0x387a3ceee869ef7009d53530517b7c972b5ede35e873cf478292b2a7bdba010434f12ed4f1a779905d3de633b8d7c735edc2f8c7770be286f6d98f57b65172bd2e4f7b68c6aaf885f0cca2bdb26bd1c64957c23db04f7af50faf6f048ddda51787d53de790fe411bdaa7b5c9e0209e8d3bb67b5034f7768b571e053dac6af7e1,0xd7bb89d2056af2af7a1ef33ddc7b90f441e7b3c18769d0a2c70af791ef13de07bbcf771b1c2b43fbc945bf037bb4b3115f79243fa02b53dd848156613bbc4b956612e4af759eea2cca7b8daf7b64f661e973dc24278f701e0b3b4c7ba4f741edf3dbc1fcc237b8cb82a5caf739ee63dca7b90a8abdc66bdc44bd56956bdc26bd,0x37bd4f779eed3dd87be0f269ef40c03b3dee53d56653dec7bccef71ec51bcaf2594b57bd4]) (by decide+kernel)
def s11d6_119:=s11s 40 [0xa37e60428de0850c49bc48410a37da044fb4289f6810a378cd8a2f8a98a2fe6145f121145fb428be1528851ed10a2c6f048851ac122147b048851bc2c4513c2c510a37886a2146fe88851f5c0a2eb8145f708851f425c517f8222f8a5458de0852a37a214a8f68852a3b8668a2f8c18a2f8c68a2f8c6aa2fb4144466f089144f,0x1648a2f8628a278219b146f1530428de0b70]
set_option maxHeartbeats 0 in
theorem s11l6_119:s11L6 s11d6_119:=s11g6 (s11h 276 7504 [0xcf711e8a3cfc7838ed521658e95f033e041fdc2f809b1cabd20777cb7f1f003dfe7bf8f711af7e8c4a1f2a7bf0d1fd801996d500e0bd2a5aaf2892b55984bdabdcc7becf7298251a7b5e9e5bf79400111e4f357d516bd1279f524abb525ed5af78069faf7bd4f739e9d472bda2e43104f7d13def93c9c7834ed41b2f1ca8fea1,0xf447d4f78d0ee696653e1018df073bc400ccb329ef621cab309ee33e207c3cf8523757c18f809f00188c7bf4f081dac3e1c7c34b47164d0ff218d95dad0df053dc65934f7b9d7e3e0843175ef4fa3a5ede0f1bbb564f6df0c178e947f80acca1be127bfcb3293c6f7f1f0b3bc200ccf851f090d6643e107c1cf831f053e087be,0xac79b8f8996560dea33cda57a2ec79b1d1d795908fdd590cac822ea79ad1fbab07c4426edbe1c7ba4f8a9f142ccc7a89dbe2657be2475608ba0c4427be22ebe1a7ba038e95ec63d428e9564e22e6310cf1b9e113c6a77e8ee81dae3b9c76309eaf8e9564f2c7c5938eb9914f56560de363b9e57a7a78d3c6f503af3513de693b,0xf381dc7fc3d8e4f78e0f091dd13b5e92956500d1cbbbdd6599437c54b32b5ef7513de523ca67c50f521f173e2cd7ac]) (by decide+kernel)
def s11d6_120:=s11s 40 [0xb80bf81564bf8028cbec3017f00c2c6f058061bc62ad97d564617f00518c3da28e02fe044f2f853e02fe02692f87de02fe016d2f853a2697f022697b95c617f954617cca4517cd8c517ca1c517cf6c517dfec517c509297c67c517c50a397442c517442c517cf74517e1247e7be3f3df145f54d145f37f145f1af145d1af145f,0x183964bf8199cbf8156cbecc]
set_option maxHeartbeats 0 in
theorem s11l6_120:s11L6 s11d6_120:=s11g6 (s11h 136 7793 [0x4f9133ab76ce9c3fb7ca4f941f270ef9333be4a7c901ef919f223e42ce8bc1f2007be3e7c78f8e89b03e387c6c9d3c65c69e9ed4f30153db1f65c7da7971a7b65d145eda9e9e020bbbb260a97ce547fe22ab9caa7b51751a79bf6be34b72fdbdb87b38f5f33a5d7d3df1922ead4fbd3afe74a37c60d4f7124faa7d4d5ba9aa71,0x1ef991f253e640f7cc4f9813d23e5e7c84dbe5e7cb81ef96b3be587cac80215b707be540e1c12198df079594599cf933bcfda731b]) (by decide+kernel)
def s11d6_121:=s11s 40 [0x51f87d8b695c3ec5b4be902309ff0616f60c2eec185f485185f0446e30dea12309fcba30bf01230be14e46e5f23716d2f853d62f87dd62f91bd62f08c8c27fe1857fc30be1d230ae1d230bf80344be19f80bf802a4bf80b13c1602782c05fc088bf81517da602fa0c05fc027a5f13bc05fc050bf82517ce602fb6c05fc1cb65f,0x42da4f48]
set_option maxHeartbeats 0 in
theorem s11l6_121:s11L6 s11d6_121:=s11g6 (s11h 156 7987 [0xeed38e9e426530e589fb00d4ba4669feaf9ce4ba98ec12e2b8097531d4d84c334007215bc24ba98e809866615b82b58ae44eb3899bf4390762b903c3cae5599cb6cbc91221c4c327e804100511221b641c783c4d4cbc43d7e867158b2c0f5afec1ce80384dc87f738882c10f31221c5043fe15ce2321843890774ea973887a7,0x5f298b21fdc50988c203fe36d03932700d4b29b7d806a12694c82365d8cb456ae3192d14c5f3296968bd8f739594115c84ca8cfa1e7a980f6260e298ac0d826]) (by decide+kernel)
def s11d6_122:=s11s 40 [0x85fe63185f0414e4f0a754573814e572d71f8538c2c6f0414e30de14e5061dce0538c3bb8185f2d7185f4510a72f853a2797c9a4b13c29c9a4ae14e4d25f0ff185b0cd185d0cd185fe61185f0fb2c4f0fb40570fb28570fb19cbe6f323184f0fb323186f0fb1858de1f60861bf90c2f87d941877381f630eec2e30be1f614e5f,0x1024615d024617cebc615cebc617ca34616f30c2ee61]
set_option maxHeartbeats 0 in
theorem s11l6_122:s11L6 s11d6_122:=s11g6 (s11h 128 8022 [0x1e3d8048099a4ab36afd5540c8bb8c5b14f3d56e6601c87b15a1001c8a64b103952fb119157fc039101806e001d166d2759e4d9e13881ec4c1c5a5fca700d49c40355bff988cc03910968ad224e61a98c64ed30d7b1ee7ec3f8cc40356fcbf3378ad406c0352db4e27349946a6421665dc4a714980745acf66ce829c4c833591,0x58299106cbc392c54c87006a899789201aa262332d5398cc892d4e65af7d2e]) (by decide+kernel)
def s11d6_123:=s11s 40 [0x251637821928de5064a3e941928ee172309e1723251bcb3c64a378648c2f8df8c2f90c8c2f90cca2f9c181a2773819e30ee70616379c0430de33816ce0ce07b19c0be703fc61ece0c5477388061dce14187d383251dc734617ce382fb61858de09b0c379c6c30fa71b0c3bb62830ef88617db0c947d0f9185f1d96c5f1d9185f,0x7430b6e8617dd14187b09b185fe450be3]
set_option maxHeartbeats 0 in
theorem s11l6_123:s11L6 s11d6_123:=s11g6 (s11h 129 7050 [0x365df360d3bee07e00fbf93f6ef81a6499c4be6aedafc01f7f3794efbf1f7d3eee7dd4fbb1e9a38da7da84facd97df0fbd9f723bcc699247de8fbc9f783eee7dd8fba1f724d94eb1316fc2cf27dd4fba1c2d2c4c7dccb421f723d327dc4fb81bca2f432481e006433eda5bede6bedc5d2134efb6bb7604d4e07b066f99853f6d,0x3f1e7e38fc41e5d35f8d192a7e30fc588e59922059f372758b8fc51f893f107e1d3256fe3f0c7e1464a83a522f81b70fc2040307f1b597e0cf4d9f823697dbcfc09f6e3b97d70fc09f7034c94]) (by decide+kernel)
def s11d6_124:=s11s 40 [0x17448c617c60c617da0c223378448c27b4089186f6830b1ada0c2c6f680861bda0c447b0ed185f1c1185f6838e5f1c7185f688061ec6042974604297c384617d52c617cdf4617cb34616cdbc617d11c617cdec617ccf4617ca0c0d13b8679418772830b1bc114186f283151dd01418770ad184f0ad2830de1a65061bfe14187b,0x25c617c85c617c85d117c62a2c6b188951ec48c6]
set_option maxHeartbeats 0 in
theorem s11l6_124:s11L6 s11d6_124:=s11g6 (s11h 134 5755 [0xbf9f3c3f4400e8da297f83f427e8001d1ec52fee00e835a40fcf8c613e765fd8fcf1f9d3f387e6cbd49f9a18c06df3a277970fb89f993f207dc5da79b2d5a1c9f3bf307e5c31f7b0febe724efcb13bf2a7e48fc51f5f361fdf943f127e4cfc91f883f227e40fc3a6cad406f84f5e8c97365df3876fc313f69df853ebc0ffda71,0x3eca7e9c63217e83e805e6cfd31fa53f247dd4d80707cfc01d06fd193bf347e44ef29fa40df913ee6ab2d5a84fd1b38b2c7e79d80747a746311b2ef9e803a3f3aec6fcf8c6b3f387e6cd80766d142]) (by decide+kernel)
def s11d6_125:=s11s 40 [0xded8844be55ed8be703e5b1dc3e4a15c3e4284bf883e4be66630be50e30be7b630be30494b633e30b63051cbe21630be7ba30bea5a3f52b1f82183366f1530430de0866e368219b8df9810c36e60430de0860c49bc48410c378c19b2f8a98c2f8cdc5d19b8be24230be3111637821888de162309e1623111bc43462237f4185f,0x1f255e5f381f257041f2d8de6ced89e1f26ced8]
set_option maxHeartbeats 0 in
theorem s11l6_125:s11L6 s11d6_125:=s11g6 (s11h 152 5804 [0xca9f7d006a7d146511fb100747ed8fdbbb7dac0121fb618d07ebcfa21fb53f687a90fd83b2ef521fb00dfb33f64f13d977a8cfd89fb018ce7eb4fa1bc4bd467ec1dabdfaf4bcaca3f5c2b281efd6bb1c03a3f587d089dfab3f54ecba71f6fd49fa834bf61fd80745fa8fd00f4bf425fa4f4f8c65365df41277e99d80747e94d1,0x9dfcb05907f28fe491813f902078d7f1cfe21fc61bdfbf3f867f04fdf1fc23f7a7f14d7f106f7f0c8c01fc235fc12ff7f00fdf97fbf7c7ef4fde13977eecfcb1f7e276cbbe906bf74699486cbbe8e6fb4ed2efdcbb2e6521f4519466cbbf702ef]) (by decide+kernel)
def s11d6_126:=s11s 40 [0x545fc427a5fc42765f3988bf888ecbf883b4be2723fc42725fc501e5f177c45fc49e25f2416c4fc4482d8df88136379cc4d8ef88284bed84e4be52515c286517f14a2f85cb6279c6c570bf6c5f0c96c5f0a14bd2fe24bd2fc06b62fb35b62f87c9627820f92787caaf93c3e4d9c9e1f260e5f2111f87c90897c5dc3e4be55e3f,0xc4589f88113f1022fe2]
set_option maxHeartbeats 0 in
theorem s11l6_126:s11L6 s11d6_126:=s11g6 (s11h 183 444 [0x459e0b3d3aff09fe03fbe7f706579fde13925fefee9fdb3fba27241dd1a65797fbfb87f6cfea0e1476fe535f8dfda3fb27f4c7099fd83fae7f104111fd03f9a4efe4b5f8dfd63f9e7f30fea9fc310424efe717fbf807f50fe991821bf27f48fe897f9c246bfa07f3cfe70e123f9a7f307091fcb1b9a7ef0fe11fc834df8103e1,0x16943fea7fd0bde06ff99d7f75fe00d69076d7fc8ff8950427e23e5c6fd0824037c6fbeaff3840ff81fef3fdc7fb47080dff13945f55fed3fd85fefed9feb3fd47fa4ff41fbe1b9c7f9c7081fe62faaff30dfe0b262728e081fe52d087f78fde09c91bd6a03fc65a10ff0967a0dfe42cf0ebfc47f80337bfc87f8cb4216a03fc,0x1befafb69b4e0dff21c2846106fe17d5763cffc9c0237d977608bdd1ff11c26460c6fd86da7ebff07fdcffb]) (by decide+kernel)
def s11d6_127:=s11s 40 [0xd2f8ddb62f8658f4e362c673809b19ce36e077381fed8ee1963738196576c1965738d832ceedb817c3fdb17c32c7e08a13ca2a2b826c50ce1425896142589e082849e70284ae70284bed0284be2461425fe670a12f92c8fc964284be09b0509bce360a13b940a12bb62592fe2e652fe24a127e224127e22412fe20a92fe22c4b,0x36e45f22f1f9bdb62bb61b]
set_option maxHeartbeats 0 in
theorem s11l6_127:s11L6 s11d6_127:=s11g6 (s11h 170 8186 [0x261d906da800465cc6636d400230e07363ec4f66535054e06365e662b5b518a1c14258c1d8168c08e6316a8db8a55bdf404615a41658b498b79fa36e83af095a419ff8ab462470216843518004c43ba195e5fe725dcfd6ada7e8ee646474620701beb5fe55b1fe17b2f3baaf7ab9919461c7013f852355b4e64c94807e0eb831,0xde9d648b7d592b584ea6564b48c3b755919fccbcad14b9989353933326e5657ab6b246387101a1da056b5ad6bc98919552d0ed52a46e6664c4c72a6a569413eaa1ab6b45ef862479d51f795bf3463070f244ac]) (by decide+kernel)
def s11d6_128:=s11s 40 [0x703b9c0ff4077385365740536573880a6cee70214ae7100429dce6c4077381c257381c280ee83817ca6c7e70214be53817c3fca17ce7c2f9c745f3928b19ce05c91ce05f95c734b13c6bdb17f9ac7e09b13c13619b338a9826c6704db71bf3026c6f04ce64f565044f56504d8de2a6d8af99b17d5947e19ad8bfcd23f0896c4f,0x3880b19ce02406741c0ae710]
set_option maxHeartbeats 0 in
theorem s11l6_128:s11L6 s11d6_128:=s11g6 (s11h 96 7183 [0x1408080fcfb90af580f901e95cc07680f101da03a36039406a25941f0a0382b91c06e7dc41e71b01b20353603440666a11800cd0192031356232780c0b15a032162ab119ab15a031406080b5017870170defb80b256c05a80b0b501a8c903c31c48ee5fd9c05080ad0148df0152029404c80a1013a0271bf67b380990128dfd1,0x204131980f0380cc4b303e2408080fd01c9ecc2f9080dcb45204]) (by decide+kernel)
def s11d6_129:=s11s 40 [0xf0c92928ee1721924f2cf0c92786485f97c6fcb13c6fca15ce19495ce19995ce09295ce0a395f8162782e04b05c09e6b7c09e5cfc09fc2c17dc702ff02852f9968fccb7817ce702c6f2e739c0de1fe589e083fc96083fc9fb03fcbe8923f4490ff2f9c0ff2c6f0ffe05f0ff445fe6d1f9ce85f38a8b19f82a2b9c40573824657,0x36b0c92f864ca42537864ca2c6]
set_option maxHeartbeats 0 in
theorem s11l6_129:s11L6 s11d6_129:=s11g6 (s11h 180 5764 [0xdde04a4090813d0271af0360199b6e40628134d8131736dc10259ddf209812871400331c448124fbd1b6f0c8abfed388441c0e28409038a09db650e0453d9a811cf669b6427b6f2811cb489adc08c81143080ffb5f6236cc4e0199be4274f0221f7536c6d7db1808e8110fba1b62408670b4df21be340846f90d1bee65a54d1,0xb28161d9769bf4fd6a737f02bbb38e0715872fe057232838a8d815902aa05434df0299b7df8dc18047346dc120523604440827ddcdb6a0416beef5bb773891024a04040a25f25027a04c3b5a810101f80333eec76b4db617c9407e71f90283b71b49f01f1f7c36e480f8019bb813902593c033408680f4fbd9b71407ad7ddea,0x1bf817471b939bf816dd9bf816d02c16a040b8009902da05a4]) (by decide+kernel)
def s11d6_130:=s11s 40 [0x5f7528be3e62f0b9444f0b9404f0b928470b9284f943e64f0b92928ce59e52519c2fcb13c105f93c2fd09c9e17eaae4f0bf445f0bf28570bf285f0bf0852fa298fd14c2fcbe17f28b1bc2fe52139bc2fca4a3b85c85f93cb3c2fc9e19284a4f0c94af2786496278648227864a02f864942f8648ab97c327a17cbd47e1925ea5f,0x3a2928ee1365251dc32ca15c32e515c32ca4a3bfc94]
set_option maxHeartbeats 0 in
theorem s11l6_130:s11L6 s11d6_130:=s11g6 (s11h 229 3631 [0xdc4ef231bd6e06d40d83781ad6f9fad4f035202d1bf81a50160dfc0d28199032a06840ce6e0665bf6d2ed9bc0cab76a7eb69fa3817902e919609bf37fdc0c22f0301df22f9a6fbe8e05f1c7046543377ed0320dff65d6ad3be25f2c6fd6af401c818d0312061366fddef75fe03703016ac76d817c532135df5a71ba05e1c6e1,0x263608576d82110419f81371e466071f1a1f620821be081410081fd03f002640fa80b9033bb816902c80260c7033205840f881ec6f819503d0de079405a1f4e3240d881e0f67bb5a0c5cde07740581b7d38d103520673703b1ed140dc2e9e07940f081dc6f81d8d465c719919440d681d503a207340e481c503813c0de78f4dc,0x1049208040e081c9045207f40aa8151044a0911be09040e2823d0472055411a8231045a08a41121c0f881e9034205c0e07b3726818cb57a07d3c7a8039037a062410c820d03f202e3eb86e44dc80e3f07e082203821d04300]) (by decide+kernel)
def s11d6_131:=s11s 40 [0x11437ba28a8ee30250bee82b49e1a6e89eebe17e05ca17d1fca17fe15a97dd15a97c26cb13c104d93c26d294be3323f09b1992f88a84d97cdb47e1366da5f0413650de1365151dca0cc97cdb4a17c2b426c9e1a61364ff81365f741365f27d1793eca279538bdc4a2fec945f2928b19c11494670ad2928ce1a652519fe149477,0x115745f74c425f1a7284f7434e50dee8]
set_option maxHeartbeats 0 in
theorem s11l6_131:s11L6 s11d6_131:=s11g6 (s11h 201 8331 [0x9c0e44414617488d611aa414446a5050a0a0413e827504e209a27826504f8e622350100504f209d1cc24e8d399f100104e37fa34c826dbfe09a413282608d2a0965e94295b95233439081fa1b6522f1c12e1de9492ca50b56e95b942f9c89ccca4b69dd304b0704aa09415937ef98244624de3049a09254cc4b6911d4cc49a91,0x6482c5058209207f1a10adcc1408415e39848da0e46415c70b89e0aa139653580510732c9bfe0ac415246cd056a0ac196482ac8d909cb6ff82a9054a0a81cd8ed1b133e204a0a71cd646c08d784084148dff04da0a8414ea2157cf235c46ac7228a37414c8295bfce6a3ff0e9051bba35829073511ad19f839a9051a09836ea1,0x4174393105ca0b81854826905b8cff1cd082d88dd87f7c16c393815a89cc100bd12c15c82cd05720b3416a82c105a20af415682604e5a0b5416a82b8dc15c4f41d5b99416839888da8e47100b059a0b041]) (by decide+kernel)
def s11d6_132:=s11s 40 [0x7cc0c5e15a51519c574a13c34ca2a33fc2c4f05f09ff11e49ff0c849ed3e17c337e17fe73897c84c7e427f0be0be14379909427fc321286ff85151dc84ca17c2b7e13c34fe13dd73797dd18e93dd0d393dd0d397dd05497dd1627ba044f7408bee9515dd2a2fba40577427a5f742765f75c8be106e8be3023f743025f74c6e5f,0xa0de97c6eca1]
set_option maxHeartbeats 0 in
theorem s11l6_132:s11L6 s11d6_132:=s11g6 (s11h 235 8361 [0x65165f486b06520c8369e902b73882fc73591b71c94833506620cb41944855b9b236c3925064a0c83818831ce171be1244adcd20c60ede1ffdf831506203fcbeab311ba12cf66e0c3373cf7dad803c4c184830506020bf238add00f981c9021880e11bf7dfe73420be417a91160bc1cd0393c4e607f7c17846f105d8f546ff1,0xd541ac835506a1c70415c27160ae41a870b906980a241a4834065937fc15ae9b7526d3ce5741a48344dd41b1dbf39589e0d077cb067a0cd419a6c3ffbe34695ba3417c82e43a37c3945df2b8e0833120ac84b06620c936e3813d1b56e8905ea0b8237a3940e3820cf4196832cd87f1a3eadcea0c01cd846e07259c6f419c71c1,0x1bd3c18aec3fb7efc1887455bb51cf8259c20820b541c283790700b4ba4abec9416238039e5068a0b2416237ec9c5837c01607b9c1bc46fc73c20b00d0c541ba837106d9bab363b7e72d20da37546d3ce5941b26ec0d8edf9cbc1e0d641a26ebc9e72ea0d536b572dfb472b5413ba0da41b2836106b9b5615bac34a]) (by decide+kernel)
def s11d6_133:=s11s 40 [0x765f2824a572828e573dd285737f2857265285f1af285fe731f8d08bc114dc6fcc08a1bc134593c2dc5e16e089e16e509e16e08a1bca6e2fe6285f0b71f945458ce08a2a33891942b8919454770cd28a8ee30650ae45e50ae45ea8ae45e5151dc48ca17c224a13c3b4a17c12028672810a570e1285737d285728d285f2cd285f,0xddf3a97c6ed117ddac7ecfe3]
set_option maxHeartbeats 0 in
theorem s11l6_133:s11L6 s11d6_133:=s11g6 (s11h 164 8418 [0xa1c7428968084cd9b8e0ecde752acde53bf2a1311c51d0c39d4fcc09a326f3a14de0208dfd37ac2addd11c21d0251234318b3898b84a512b099cc55e51d98da9316a168109042664cd91470c7411a32a7e66245c2e0f4c60121fd51c20abed0a68e08e7e2cd0cad65f0aaca6f5a802b449a6f593b06a11a28e46f13926f18f63,0x1de90faef56656f208e48e921bda8e405bc7366f1689bd1c835aaa469da6b2ac3cadde97dc238e3a244b4842833e6f499bd66e380ec5378b4fe716473338e4ec5129ac8b0eab7765f6caa794272d1c623883]) (by decide+kernel)
def s11d6_134:=s11s 40 [0x87093197c384c2cbe3c61c25f2b71f87095b97cb0d013c384b0d01bc38412037b40e14077404c65f4056e5f0e10852fec0e12fb813d2ff438ff609e97fa147fd063f8191f9bea22b946a22f946f4097d53c7ea9e51a5f2cd445f7ed1fb813b2ff3f8ff609d97f9f47fcf63fe791f9bda02b8dea22ff3b8de97d0547e82a37a5f,0xe12c4f0e1044f2631f]
set_option maxHeartbeats 0 in
theorem s11l6_134:s11L6 s11d6_134:=s11g6 (s11h 106 1068 [0xdf211c8445088096d0c023fe308a10f421c84303089a384350861a7fe10242168428d14e8308a10741fc1c212ed08b147668c001c2106c20e18410832104420237e10542068400d83fd082210334ffc2048404d3ff08020ff41fc83f4337fd4e6e9e0e35b8fbec1fa1fe0afb61bcb3bcbe5e36f28377fe57b6b7b6a74fd0f10f,0xdf80cd08886130cdf8391088096c0c248424f7017]) (by decide+kernel)
def s11d6_135:=s11s 40 [0x4297cee42149ebd210a4fe8d0852f9188fc8c4214be0900429bda200853b842aa2f9dca0279dca008537a02312fece8b2fece892fec0a92fec2c4fd8089fb0117da6c2fec2692f8a48ff60a497f640e97c78f617f626c97f602406f69b101df62a2fec0852fa01492f842a6097f626097d040d97d033a97c38559c9e1c25864f,0x5484297c214b13c104293c104297da0]
set_option maxHeartbeats 0 in
theorem s11l6_135:s11L6 s11d6_135:=s11g6 (s11h 217 8456 [0x15aa2b465414a2f88e3147a1b883011bd3fe307a1230c1e18103fe1231ff844d091053b4242898c1e84810900603423e03f0307211e01621feb309683423a847108d9bed6607611a42326c230845953680cc845d08a1a21aa11600cc3ff08aa113422a680cc10c421a8ffc228844c6f9a8b087a10b0d3c224473087210d42141,0xf5b099870b6d6fb42a7426c84d48a4d256fdfa7cc8e96342db426884cd5429a4ad59850991b79426284c1097a12e3566376d846108c0431086a3ff08b9a6dbc938fb092861312e21818dbc9b89d4dcc15d7abe2755f90bf0a12d4258849030911ca1d2825c030287d84ad095212942505a51093a1262fc6edb85ec2328495092,0x5a0c9c60d37df61362d0685043850109f90c9a2bdc27c84f48e58e9712e41830b2faa6534549a5d7abe13c12d884d509d9b84e96f6f61394270b2d5a32697b182d53ab65db09a21370c14376d3]) (by decide+kernel)
def s11d6_136:=s11s 40 [0x464f0890ed27b40ed2c6f0ed445f0ede45f1c12c4f04809e0900cd99c54c120338241b8df98120378a9a02ba0dc5fcc80be1ea3b688088cced0225019da202c676809019c3d46ed03d4ae803d4aed1007a9dd0722bb441c8eed100769dc225013c3d47e83917d007697c12227824088ce81c15d12a2bb44057402465f4019a5f,0x20ed27ab48fd5a43b4be1da4]
set_option maxHeartbeats 0 in
theorem s11l6_136:s11L6 s11d6_136:=s11g6 (s11h 167 8473 [0x760c3685550aa215342a485450a8214f429c85350a3a146426212d308ea14c429685291bab7b284c0308ea12f429285210a3a14637c28cd6139425260163456f6cbf2a128428a6c270849d0942dd58498d5a50b32968e00485ab4e36a3753a650a22143428670b4df223856f604ba061a385a85090a11be10b56602cc6ec25c1,0x8e2f56fa0e079be707f00e90b3070b2966b2faadf30e9c12f0188c357d6612d066de518ac2c285010b22325858d09fa1637709f212d2cc2d7c2c46d66142c28580afec27a84b10afa13b0e12b3615e370aebb09d212a42b8856d0ad2159429e85250a7214842ae85350a59bde1d3685110ac21564294855d0ab23756f6874d09,0x7972b7d870090b41b859c16417ff6d1b5be9271]) (by decide+kernel)
def s11d6_137:=s11s 40 [0x4bf1232f891aa2c6f12344a8ee19a589e083349e19a88be19a8564f0cde8f278668b697cbbc7e19a5de5f3650cd2f866aa2c6f0cd44a8ee19aa90acde19a2465f1832c4f0f317b40f3279d28bc225113da742fb4705f68a8b19f9162782e44fe560bfc8c9cbe7763f3bbe45fe44464f089e44fe4a8aed391637f2445f0ed2c4f,0x246589e0848c9e24688be97e3f]
set_option maxHeartbeats 0 in
theorem s11l6_137:s11L6 s11d6_137:=s11g6 (s11h 203 8552 [0x3332d3b9b9eae031d159ed5c002fd89f157eb0048098cdb169b5bfe2cd2170b4b359a75339b7fa129a399e95bf723983a7dd8c461987f4921fe7b56fd8e381b0fedf8966231083f8b2e11749bfd0a10c3c18848e806212399f15bf5369c3f87f4933eab7e8a014273f2b7e670b8df085bf20c03a087f6f84b59a4df71bed7623,0xe8cc6326d49b537ed3cb8c5bdaaafdfbd932ad1932ad6fb00e16fc56d8fbda3a23aa8f318b0bb7f6fcbebc6dfad5e7b2b6c7d4e8e98ead1cd2636fd3cb8dbf6fbb7f0eaf72c891d218a4de8c54147483152df88c546c0387635ac636912aea2b82c18c58ec628004489b395add259f15c042fda5a39c47347510ea112f218945,0xef5f]) (by decide+kernel)
def s11d6_138:=s11s 40 [0xf858b827886b827b8e85f82f445f677445fe865e5f7065e5f0972c4f0412e4f0974212f8e78fc25c73cbe2de12e5f2f11f84b97897c104ba2378e7a22f978a22f85884b93c43425c9fd025cbee025cbe89516338244a8ce16289519c43512a33f444a8eee1515dc22547709744a8ee1ea88ae1eaa8ae1ea8951dfa2a2fb8545f,0xe1824be2dee0bee17acbe09c2237907a22]
set_option maxHeartbeats 0 in
theorem s11l6_138:s11L6 s11d6_138:=s11g6 (s11h 208 8577 [0x19c433450ed0cf070cc8982433e19090cf0eb1130e86743208675809863be19c36ff930a866cdbff0cd219943302610e1121962b92730cb9c25432a5930c921944322864d0c813b85a863d0cb219550eae10897d0c5e861d1386213386510c9a18e431a86490c8a190431e86390c6a18c44e18654d3b84616ad5eeb15e4c3161,0x1a0a5384650e21b2ffc354869c4c7a1ab43546886c86a44c700685ff86a10d3a1a60c9419d6a2634efa1557f113068694324a1a31d683acc4c621a436ffc33686990d2a1d55fc04c589880c640728ffc5aa5ff19180e51ce8434819184c51a2381a32321a243301c34676d463101526b61a2131286843228eb24340867d0cea,0x21b4132abff0d3a1b30b8886c8238a19a0c8886c44ca21b10c6c86c007f80df435e190c035168e504afe61ae2d5a86b50d621a94330680d08650e36a83570c50d68642132218d0e36a193369c0330e84570c10d60641132018cc386a0d]) (by decide+kernel)
def s11d6_139:=s11s 40 [0x8c6e347b8ae2ea3f175dc5fccd165fccad65f2351fe62352f995e62f9bfa22b932a22f8d7a22f8245b8df98122378798227879a22787982446f45b8bf99117fa05497fa162782e84f05d0bfd3a54be5323f299e85f05d111bca65117c2c7a13c437a13dc05497dc162782704f04e0bee3a4cbee3a44be106e0be41e3f7041e5f,0x2af717c6]
set_option maxHeartbeats 0 in
theorem s11l6_139:s11L6 s11d6_139:=s11g6 (s11h 200 106 [0xfc356866cb569f093876266031d898243845ab4e1d1b4e6fc63a0e1c13e1071b50e013c32c6f2f839c35436c19284cb863938da86550a1a04c2ff286fd0df1f063e087c04e1a17f9437a86f08ea0eba436a19244cb063836de7df7c150dda1ba41fa86e4e192169437086dd0db21b5218e290037186355ff19110da06440c6e1,0x86f90e721cc437887450e5a1be43a07c40bfe21cf439c865cf8797fb23ac3b010a221c3435c8680386ecd6f2bfd0dffbf0e4a1ba2d5a4ee201becdf8c801c3905ab4ebf1c3f439a87310e5a1ca23aa3af44cc863f1306871c38724d37ed0b7814321c8438e87190e29bee3db0e202de35f0a2d1c870ce3684654384870421b2f,0x6f1ebefd41c5035faa37afb8a06bbf4ec935de1d434dfde91e81954efd19659e32c91df0cacef465943801c3a687489d7fe439e87350de9665439686fcb3297fd4394]) (by decide+kernel)
def s11d6_140:=s11s 40 [0x4be35fd325f5ef1f8d7af797c11c093c142593c54f713c2ac111c2ac113c2ac16e3385582dc6f1a304471a305b8ce0b73399bd9e416e3782dc3a66f042ea4f042ebb8df9813459bd5ac113f32b58237e6e97046fcc3364fcdb89e088d49f98111a9bccaf30237ee189278246d278250d27e6121279c08fe12c7e156370abdc57,0x28e88597fa7c7fd3a3f265e9b2fc268fe13499]
set_option maxHeartbeats 0 in
theorem s11l6_140:s11L6 s11d6_140:=s11g6 (s11h 222 8660 [0xe555fafe8fe96dd62e56010dc2abdb85d7c5eac0191e81da6269032d96b6d155e4d187a8f391dc0cb48fc0590cc819908f316632e89a30cb8199115ab0044768b1d7af09887a19803c7e02c91e423b21c43327e21e8667093461fa4d1a285600028f111d81bfacb5ea1fdaf51c56ae288de8eb8eca34657452a319606f7144d1,0xb8aa601953147b08ef0ed71d98e99bc9a50cbeedc701bc5da59988e31560213347ac76b3664d386610cecf57154f337ccce6b33789e0af3d7e335b3d5c54300a8c558074ccde33b3d5c546bf336f94dedfaf6bd7abd1ea09346268024ce1dda621993f10f43328ed51d9699933a26803300ed454c9a60acc9a01bcec57008136,0x339adff4636f403c772f68da1e33825e9d3910a6f0fee0a84dc1571c0efa9e8a37009af22545c258d558093bca7b29cd6601216782c6cb692]) (by decide+kernel)
def s11d6_141:=s11s 38 [0x3ab47fd563fea91ff538ffa947eeea3f6271fb128ffa8c7e75a3f5071faf88fe13c7f09e24a5f5331fa9989297cef47e77a24a5f7971f8cfc2497ca7467cbfd423f60b1fa4b8cf97d28c7e94628e5f5311fa988a397d4bc7ea5e28e5f33f1f88599f97c42d4b4be53a2165f4b51f885a5a97d05c7e21682e5f]
set_option maxHeartbeats 0 in
theorem s11l6_141:s11L6 s11d6_141:=s11g6 (s11h 194 1650 [0x21e346cbc3f61a7f65dbf7cba7c3f46db0fc9cf213546c3f057dbee0fb40a46f539e2e87dcdf69e05234bdbb66ffb2ed87d878c11f11e2c2e6ffb6c1f497f0fa8f187678a9b2fdafdc9cef27806687d10f99b2ee7d3bf73c510f921f139f473c5da7c3e2ecbb9f487b90f81b73b89f0f7bb87b8e7813e5f47bc533c510f6826b,0x27f6df5b1059bd97882833d1b882433d1b104220713586c40c814cd3c8cdf620537d976c4083c908fb8f2244063c91db5fbb39fa47d478f93e20237dfb9e428804e7e13cf1e440047d033c8f2143fe4fedbb7e8d3db0ff13fb6cdc69fd97b7e5eddb4fea3e43c6d0fe867717b7ed83f0fdd1cf3004487f033b9a33b002]) (by decide+kernel)
def s11_d_6:=(((((((s11d6_0++s11d6_1)++(s11d6_2++s11d6_3))++((s11d6_4++s11d6_5)++(s11d6_6++s11d6_7)))++(((s11d6_8++s11d6_9)++(s11d6_10++s11d6_11))++((s11d6_12++s11d6_13)++(s11d6_14++(s11d6_15++s11d6_16)))))++((((s11d6_17++s11d6_18)++(s11d6_19++s11d6_20))++((s11d6_21++s11d6_22)++(s11d6_23++(s11d6_24++s11d6_25))))++(((s11d6_26++s11d6_27)++(s11d6_28++s11d6_29))++((s11d6_30++s11d6_31)++(s11d6_32++(s11d6_33++s11d6_34))))))++(((((s11d6_35++s11d6_36)++(s11d6_37++s11d6_38))++((s11d6_39++s11d6_40)++(s11d6_41++(s11d6_42++s11d6_43))))++(((s11d6_44++s11d6_45)++(s11d6_46++s11d6_47))++((s11d6_48++s11d6_49)++(s11d6_50++(s11d6_51++s11d6_52)))))++((((s11d6_53++s11d6_54)++(s11d6_55++s11d6_56))++((s11d6_57++s11d6_58)++(s11d6_59++(s11d6_60++s11d6_61))))++(((s11d6_62++s11d6_63)++(s11d6_64++s11d6_65))++((s11d6_66++s11d6_67)++(s11d6_68++(s11d6_69++s11d6_70)))))))++((((((s11d6_71++s11d6_72)++(s11d6_73++s11d6_74))++((s11d6_75++s11d6_76)++(s11d6_77++s11d6_78)))++(((s11d6_79++s11d6_80)++(s11d6_81++s11d6_82))++((s11d6_83++s11d6_84)++(s11d6_85++(s11d6_86++s11d6_87)))))++((((s11d6_88++s11d6_89)++(s11d6_90++s11d6_91))++((s11d6_92++s11d6_93)++(s11d6_94++(s11d6_95++s11d6_96))))++(((s11d6_97++s11d6_98)++(s11d6_99++s11d6_100))++((s11d6_101++s11d6_102)++(s11d6_103++(s11d6_104++s11d6_105))))))++(((((s11d6_106++s11d6_107)++(s11d6_108++s11d6_109))++((s11d6_110++s11d6_111)++(s11d6_112++(s11d6_113++s11d6_114))))++(((s11d6_115++s11d6_116)++(s11d6_117++s11d6_118))++((s11d6_119++s11d6_120)++(s11d6_121++(s11d6_122++s11d6_123)))))++((((s11d6_124++s11d6_125)++(s11d6_126++s11d6_127))++((s11d6_128++s11d6_129)++(s11d6_130++(s11d6_131++s11d6_132))))++(((s11d6_133++s11d6_134)++(s11d6_135++s11d6_136))++((s11d6_137++s11d6_138)++(s11d6_139++(s11d6_140++s11d6_141))))))))
theorem s11_l_6:s11L6 s11_d_6:=(LA (LA (LA (LA (LA (LA (LA s11l6_0 s11l6_1) (LA s11l6_2 s11l6_3)) (LA (LA s11l6_4 s11l6_5) (LA s11l6_6 s11l6_7))) (LA (LA (LA s11l6_8 s11l6_9) (LA s11l6_10 s11l6_11)) (LA (LA s11l6_12 s11l6_13) (LA s11l6_14 (LA s11l6_15 s11l6_16))))) (LA (LA (LA (LA s11l6_17 s11l6_18) (LA s11l6_19 s11l6_20)) (LA (LA s11l6_21 s11l6_22) (LA s11l6_23 (LA s11l6_24 s11l6_25)))) (LA (LA (LA s11l6_26 s11l6_27) (LA s11l6_28 s11l6_29)) (LA (LA s11l6_30 s11l6_31) (LA s11l6_32 (LA s11l6_33 s11l6_34)))))) (LA (LA (LA (LA (LA s11l6_35 s11l6_36) (LA s11l6_37 s11l6_38)) (LA (LA s11l6_39 s11l6_40) (LA s11l6_41 (LA s11l6_42 s11l6_43)))) (LA (LA (LA s11l6_44 s11l6_45) (LA s11l6_46 s11l6_47)) (LA (LA s11l6_48 s11l6_49) (LA s11l6_50 (LA s11l6_51 s11l6_52))))) (LA (LA (LA (LA s11l6_53 s11l6_54) (LA s11l6_55 s11l6_56)) (LA (LA s11l6_57 s11l6_58) (LA s11l6_59 (LA s11l6_60 s11l6_61)))) (LA (LA (LA s11l6_62 s11l6_63) (LA s11l6_64 s11l6_65)) (LA (LA s11l6_66 s11l6_67) (LA s11l6_68 (LA s11l6_69 s11l6_70))))))) (LA (LA (LA (LA (LA (LA s11l6_71 s11l6_72) (LA s11l6_73 s11l6_74)) (LA (LA s11l6_75 s11l6_76) (LA s11l6_77 s11l6_78))) (LA (LA (LA s11l6_79 s11l6_80) (LA s11l6_81 s11l6_82)) (LA (LA s11l6_83 s11l6_84) (LA s11l6_85 (LA s11l6_86 s11l6_87))))) (LA (LA (LA (LA s11l6_88 s11l6_89) (LA s11l6_90 s11l6_91)) (LA (LA s11l6_92 s11l6_93) (LA s11l6_94 (LA s11l6_95 s11l6_96)))) (LA (LA (LA s11l6_97 s11l6_98) (LA s11l6_99 s11l6_100)) (LA (LA s11l6_101 s11l6_102) (LA s11l6_103 (LA s11l6_104 s11l6_105)))))) (LA (LA (LA (LA (LA s11l6_106 s11l6_107) (LA s11l6_108 s11l6_109)) (LA (LA s11l6_110 s11l6_111) (LA s11l6_112 (LA s11l6_113 s11l6_114)))) (LA (LA (LA s11l6_115 s11l6_116) (LA s11l6_117 s11l6_118)) (LA (LA s11l6_119 s11l6_120) (LA s11l6_121 (LA s11l6_122 s11l6_123))))) (LA (LA (LA (LA s11l6_124 s11l6_125) (LA s11l6_126 s11l6_127)) (LA (LA s11l6_128 s11l6_129) (LA s11l6_130 (LA s11l6_131 s11l6_132)))) (LA (LA (LA s11l6_133 s11l6_134) (LA s11l6_135 s11l6_136)) (LA (LA s11l6_137 s11l6_138) (LA s11l6_139 (LA s11l6_140 s11l6_141))))))))
def s11_x_6:=toC16 s11_d_6
abbrev s11L7:=LevelN true s11_T 7
theorem s11g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 6 81 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s11_PM s11_QM s11_C16 s11_x_6 Wp hs=true):s11L7 Wp:=levelStep_fast (nx:=s11_x_6) hs s11_cfg s11_l_6 rfl h
def s11d7_0:=s11s 40 [0x12805f2427a5f242765f2450be4a517494a2f9c245d3848be49b17c90c2f92145f0048be48717c9682fc4245f2418be20917c9102f12205f05509f51117d0542fd4285f6d50bf50617ea0a2f80a85f1d50bf5031789542f0d28bc5946e2ca3f0bd1b85e8fc30c761863fbc3bbc3f203f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_0:s11L7 s11d7_0:=s11g7 (s11h 700 81 [0x99f2bc139a480520548b5e8ad76f9f2631eb279f1b196b2f6644db9efe4f7f4ff496c7ad6b5ad6dff9cfa915dcc56b1c56b5ad6b5b571f1d6b5ac7178ad638ad6ba98ad638e2b5ad6b5ad713b988eb5aedc56b5988bd76edac5f578a7fb1c56b21224e45bf8e2f5b62b5ad62fa4f3f8abde6b5ad6b19ac715ad71f16d6b5b447,0x4c4e7f316a997933273cfa92554965594ca3133d29e61cca96f34ec9f1243a928b1fb3ed129233358d66b452312704e69e5240a91cb7a5a2b69f4da7e504ba98522f87c799734e6f4f09ec8f524143f5b7b93632bce2b352f275e38331666cd89d53ae47f916abe8e7fdb2df7375dbac279c5a6f36ac8c929552ce55ee25e4c4,0xd22b1d6b5ad6b5e99d322b5ad7335ad7ca32b766ec8ad73fc9494947229fbd3d8afa62bb123a3915ad6b5b4c73f8c99179f4d6b5ad6b5ba915ad61315d2ba475ad6b5ad6b5ad6b5ad635ada38ad6b5ad63ad6b1c949a9452a2574af98536e724fe9ff24ca934a2f12b5566be614d29db3fe480526949b5afeef599f916ad66f8,0xa57299ca1f99ca9b2ad24d6919fe4b2f64c294ea39cf4bc91c494515af5eb4f15ad6b775ad44c496fbac75ad6b3d2b5b692f56f488e26ebb7159395d2af59715ae7f8cf24e6959f5915ad6b584cbcac8c92915e591c5dce9922555452254f15eaf9f11ad6b5f6b59d4d638ad6b5b63c8858123ad6b993e67ccac93f273fd273f,0x254cd546554150854cd59e58f5f6358e2bed63b56b5ad6b5acbcbe92d14c5546d63f46d5865159a97723de466c8964a38962a2b5ad6862ae0d55ad6de674f792295045688eb5ad638ad67baad6f7a891aab5af2753b99f96d37e79488e7629d6a7628ad6dad67358e2b65239a5a792f9958be29c56b5ade6b5979313026c4900,0x5ad69c56b5f713b9ad6b5a0eab5a897d39e4a75319472414e9544153]) (by decide+kernel)
def s11d7_1:=s11s 40 [0x181325f099145f001325f1c1325f201325e4191f9798fc4fc7e2263f243f241a25f0cf245f241525f24589e08913c1122f92445f24a8bed0917d0122f9256d2f9209527dc1792b84f2570be20a3f2420a5f0e31f920e32f8ce8fc674917c2bc7e482bcbf587e4ab17d90fc9322fb01fb0245f803f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_1:s11L7 s11d7_1:=s11g7 (s11h 1052 193 [0x29305240a44148028f051c0a34146028b4ff0a280ad828a05120a2014393f09a4134023704420534143014b0364bfe0d8012d023204b43d4e142028305043fe140027f0e13f05e13e827c5b84f66e7f84d64e123022f042a082c0fc01e0037206e1af0780384f4e7e5e0c9018502ec05400a793fd82b009e4096011804f018f,0x20ae015b82b602940a1c15a827804be07383833004400b782b405660ac8385621785600abc15702ad05580aac15502a905500a9c15302a505480a8c14482610510097412c02470460085810602a205420a800f881e1037406900c98186053e0a7814e829c02da054408c814a7470a6c14d029905300a5c14b0295050e098014a,0x407880de81bc034a06500c3817902f005500a9811a04c01785ac0b54385a877370b4c16902d15b85a06c2cf02b20a2414439f06943859cd783c4cfe16681700598f70b2c16502c905900b1c16302c53b85880b0c16102c105800afc15f02bd05780aec1448288050e097c11c022203f206ec0bb8152025c046809707dc2ba057,0xf80bec17d02f905f00bdc17b02f505e84e17982f205e20bc017782ee057a0af015d828a04d6ec2620472088c098012f023604bc39c2ed05d81c2eb05d40ba417402e705cc0b9413c026202b20528145016902d00b900f781ee05c60b8817082e005be0b7816e82dc05b60b6816c82d805ae097812c82480462085c10681fb03f,0x18a02f405740c6011c062e0c5818a831406260c481888310061a0c3c18702ee057c0a2c136018d061a0c3015b030b04c60928112021906141c228032c0624098811c0224062c0988430906100c1c18302490464086010701e3037c0f06540c401550260046c0ad8738bc3050e182030306040c0418002ff05fc0ad413582fd05,0x6c0cd419a024c03fc07980e101a806660cc8386620cc0197832e065a0cb017802c0051a09b8125813302660cac195031704501c71786520ca01938326064a0c900fe81e50382069c386460c881908320063e0c7818e831c031a0c3c18702ef057e0a30136818403060850099013206360c6818c8318043407f00f201c0034c1c,0x147827104e00d281a4834804cc0934107820003d007100d5070d1c0be015f026c047c08f0136023c10b0c1483b0d181a28704d409a834403fe079c0e181a902f6057808e818d0bc70d0c1a1034106800cfc19f033d06780cb4196030d05e20b04147026f0268047409a0433b06741dff862e0c3419c0298066e0b9411f023d06,0x241390858e0a51d827004e01a6835706ac1c25a06aa0d501a98352067c0cbc197031d06386c31205ea0bd016302c505260a4813997f849e08e811982250436084410101ea038c06b009b813706a217869a1c350069e0d381270210040207a40e281ab0bc17d02c0047c1a6834c06960cf419e031106200bcc17902c405840a44,0x27604ec1bc837806ee0dd81ba837406e61c3720e1b8837006cc0d9c52a86a60dbc1b7036d06d80c68189830605b20a90140036b06d404e809d036906d00d941b3870d981b28352069e0d2c16c02d705900a8c13f827405ca0d901b1836206c20d801af826304a0089810e01f306bc0d741ae035b06b40d640cf017106b004e5b,0xc9048009f0120085ba0a9dd872a0e501c983920e1c88390071e0e3809e813d071a0e301bd036506aa0d401a6033406600c5018382dc05b60b2415302821ff09d409e2bf827810e2c1c5070e241bc836507100e1c1c30298070a0e101c182b607040e041c001ca06fe0df81be81d302c80df01bd837a13ca1aa02da054aec2510,0x1b8036906800cd4198832906440c5818482f705be0b2c1548296050809dc129823b0468089c10f8213040807b00e401ae027e04fc1d103a107401c38c06d01c344067e0c6c18a830805ec0b7816502a8052a0a0dbfc39f073c0e741ce039b07341784cc0948109020303d6071c0d6839907300e5c1cb017f02fc05880b0813e6,0xf41de03bb07740ee4387440d981bc85e1a6818d062e9fe0ad826104c005640a502b504f00820114019d033007480e723f1f1c2e20568ec709540a1014207700edc1db03b507680ecc1d903b107600ebc1d703ad05c20acdd8e12a03ac07560ea81d4814102820b801553b05000a003a20e1d403a7074c0e941d203a3071a0dec,0x59d877207380e883eb4787d40fa41f403e707cc0f941f203e307c4687948ffcc3e10e1f003df07bc0f742f1c3dc07b60c901ed03d907b00f5c1eb03d507a80f4c1e91b1c3d15b87a00f3c1e603ce079a9ffaf0f3017e83cb73fd87941c5e1e483c8361e383c6078a0f101e183c207820a841e035e1de0159077ee7c3b9077c0e,0x7f854210259c408080e10181fc83ec343df07b00f301de0198080a771010201840208021001d0fe51e1f6019b7b87fe0ff81fe83fc07f60fe5ee1fd3387f40fe41f903f107e00fe01fb83e507bc0f5c17e83f602b206e81e703cd07760ee80e93a1fa83f407e60fb41f603f207e20fc12f0fbd6e1f73387daf70fb0d9787ba0f,0x820103c2070407080c0fe81f683e6081ab710311e1f6ba1fd040b08140f0f801ec83cf077c0ef40cea]) (by decide+kernel)
def s11d7_2:=s11s 40 [0x13b205f2050be42517484a2f9c205d3840bed8817c80c2f90145f0040be38817f4102fc4205f0c40bc18817c4102fea205e67d205f20cf65f0dd1f86e902f9638fc816397c5c47e2e240be3ca3f203ca5f09d1f84e902fae1f905c5f8c3f8c40be1463f201465f041324f099445f401325f281325f6c1325f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_2:s11L7 s11d7_2:=s11g7 (s11h 780 1041 [0x98ad7a272955ad7f6a84cbf8acc49996f7325c81456b5ae5e2b8fc9d56dfb8b33efb2516db4ab5ae3c57daf1951897f15e7f68e4e4dca895d2e6674cf9bb37a481549ba9a137e4bd577a4c52c8a1959be131499295ae9693665650a8acea696594b3eb313723735bb98934e60d53c5475f84da686564a451cb60cd097a55e751,0x66e36e2d0fc05a2d6533617995e2d479f511c53ad69a53cf092297b6e70151c253ff46bc92ad6b5ad6b5bbad7a328fbf1ea2f11c46b5ac054549ab203585b932ad6bf75ae4cca9df144718ad3f8ad3ed158e22f5aedc5b15ad6b6139fd8cad6b17c66af498e2b5ad6e2a8b8ca384a8acd6b5a7fd317a2b5ad61fff0a2bcd9474,0xb379463d9bcad158e2b5ac5eb1c5602c01133aea2b5ad6b2d546648e31fad691afc6bf528bcdb3a7b497ca6d2fe6bf12ad6d178eb027435c792dd4475adab58e2b5ad71f8f90a02c326d6b3724a553017c855ad6df4d57abaad6d8a992657cc5180b05adab5a75ad6931371b716d3e51a8e22fabc43c56b2ffdaacffcee628ad,0xe2a81aa08a9228e09804af52fd6b2513f9452155ad64e41152d2151046c2bd9a99b93ea48652894e353914f651c1154ff046d9fca25a9944f254ff6d15ad6b046458a8ac05904c41141c99f31da8fa9cffed2fb6bf1a82324f9fcadd93b67c4fb4a6b29aea7429fca3822815ad6b016428a654f1922949953394df53f544711f,0x484525549f503d4b2e54df538151c552d54c56f7b350494b5db87e8e6acc7ab8aaea8f1c920a58af68caa34b9fc74ff66ad1c5ac822e812e2411d7592d54dc54695485045c08e9a23ad64028b0904591caf396df9e125829aea8aaa86a08b056b5ad6b5ad6b5ad6b5ad6b04c07315a48aa6554c99a539a78c926a4a2960a6029,0x955b141270d71fae04f493214c952bd4d154d947df15ab5c4cb4bd97d34e744f196e9412627ff24e2958a5ba9f0a7caa68ab2af79c19d024c5b405a14904c008d84e351c40e70ad6da74cfb8fbc948a62a98ca962a5abffaad602d10c543553e3e7f68eb375db8ad6130fc5a69ba8a70a08c8714f2a25dcd09b52d12824a2fa2,0x2eac934bda9aa3b56b5b897d3424885749412a168ad9c6a87aa90abe2f62a0951638b452c8959047456a8cb92854f0557d5a0948719194f3324129122a6f2a86a2b2d95b68eb912265a9d6a8d2ab4abf282505ae3f29c4c849e94b3124128024e040025f2b4d453fd53]) (by decide+kernel)
def s11d7_3:=s11s 40 [0x42e2fb0105f343f1068be20616c40c2f88145f0020b600417c40e2f88d05f8820be2031784062f82d44fd488be83517f5142fb6d45fd430bfa8517c06a2f8ed45f11a8bc7863f2831f861f91e8fc4cc7e40344be19e40be402a4be40b13c1102782205f2088be41517da102fa0205f2027a5f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_3:s11L7 s11d7_3:=s11g7 (s11h 1119 1139 [0xbba17702dd85700adeced45230a2812b43de74a02e85db0bb468bb217602eb85d657f17382ea85d40e2b7056d676a2e985d20ba2689ae12b02da73a517402e785cd0b9c1ebf8b9a16e82d785aa0b3e17302e585ca0b9217202b605320a90171c462e76a28984f609da12ac3d898017182e285c40b861708d3e973a515add88c7,0x6823d73b5d6545240a2a13ac27184d9098812c024a051cb899122fd05f90bf017dc6b2e74bac28bec17d42fa05740ae4ced4712bc3d8be668be417c59d28be017bc2ee05cd0ae214cc472e76a26c04ae0b7944173a517b82f685ec00ba17342f585ea0b2017a42f405e70e2f305400bca17902f185e20bc23d22f005df0bbc68,0xf06090c10181c2bcb3a51db145c3031a3028604096612119d28af015dd9da89641ef3a5017c3018718083009a30005ff0be017742eb05d00b7a16d02d805ad0b4816382bb33b5145828304f909e06c4da098a12c428e5c48f3a5017c38bde173c38b7816a02d1859a0b1a16142ff05fd0bf817ec2ba85730a9e153829f053d0a,0x62c0c56189c02c862a37fd28c529febf28c504ff631387189831286240c461888310861e0c401c61f5bb602b84cd6bd5e30f13ed1c61d0c38186c38bc61a1b8c32b76c6184ff185daf1848afaf15c6580546160c2a18503098612578a30886100a5614ac38b7e15e99ca8e28c04b4090aef395183c307060d3460c0c1618282d,0x5b0cb4190c296863e0c6a196432c062c0c5618795e2f46570cac195432a2dfdc52c0ca618f431a0620346110c204fb8cb1e32906510ca0193c327064d0c98192c32506490940192032386460c8a1910321bb190832086270e320063f0c7c18f42f1c63c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b83168,0x88c30b19f19cc32f86780cee19d833a86746bf19cc33986640ce4ec64a0a6018bcd185433886700cd414bc32006370c5c188831086140c2619bdd19b99e7f80ae19b4336066b0cd41971d8c8814b831f86360c5a68c2419a4ee33406670ccc19943323a32e3b128033186627b8cc2198032f865e0cba1971ee32e06567632a86,0x4b06950d281a4c38d241a44348068f0d1c1a34346068b0d1412858728d121a2034386860d0a14d99c28e34206830d04c9946814591c66d0cba193c29a06330c64189830e866c0cae193832685330c62189430e1de340065f0cfe199033f067d0cf219ac33e067b0c9819e8299063b0c78189030d86790ce6192c29886380c601,0x71f1672451b1c38d8c1b142522e851b1036186c20d0c1a199ba8d801a0c360068363aa27306c10d801afc35f06bd0d781c6bb0d741ae435c06b70d6c1ad435a04a35eaa35986b20d621a1434286b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e84a20d381a6c34d06990d301a5c3,0x6f60dea1bd037986f20de21b9c36486e90d961bc037786ee094ab0546ed0dd81bac37506e90dd01b9c36986d20dcc1b9437232a51c6e30d2a18ac34b06950d0e190dde7c6e20c6e17637006df0dbc1b7436e06db0db41b6436c06d70dac1b551e36a2d7568d941b2036986d20e36886d00d9e1b3836686cc0d961b2836486c87,0x84390071f0e3c1c7438e071b0e341c64253070f0e10019438e301c5c38b07150e281c4c38906ea0d981ba03888710094c1c3c384070e0e1a1c3038586c20d621c2838487080e0e1a5831606870a6ecd97a383071c146e38207035b8e04578e021c005c6ff0dfc1bf437e06fb67f129590ae44b60ae54a03206fa0df21be037b8,0xdd2c9945356bc7500c74f278e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a029a51cfc39f073d0e781b9c36406970c5a1a5c322073b0e741ce439c07370e6c1cd439a073317eb9ff2156e44b952d34bee39907310dce1cc0364071cbd90a8e5c1cb4396072b0e541ca439407270e4c1c9439207230e441c,0x1de03bb84a80eec1dd43ba07730d861ac834c062e0d1014e19aa8ee40f1dc43b8076f0edc1db43b6076b0ed41cc837506e80ed21da19c5f1d9c3b307650ec81d8c3b107610ec01d7c3af03c75d0eb81d6c3ad07590eb01d5dca44a7514a3ab073d0e781ba837486e80d941a603443bce38eaa1d503a987520ea21cc036507310,0xd223c7a30f441e8431e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e2824b8788347900f1e1e383b9873e0e1a1bb0385878d0f18769478b0f141b3036587730e3c48730642a3c4069a0d321a2434c8645478a72ccd62ce48a3c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef2,0xef03dd87ba64ea3dcb2851ee03c59d951ee0eda8f6e1e403c7878e0eea1c2037307b60dc81a6d8728d36191dd1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407740eac1cfc38706ed0e181bac3979b8f4eb71e98d8be3ba07560e03c006a73f9fc4974bc6c40d661a6834487a50c8c1221992e68a9f6e46a3,0xa0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87b7092e1e20d1dd838784a20d38128434e06487b8fb41f6438fb01f5c3eb07d50fa81f4c3e93225ca947b71d93d23e887a50f101cb839687d00e3e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f82cfe3dbb2151f003df87be0f7a1,0xfdc1fb43f6063f587e]) (by decide+kernel)
def s11d7_4:=s11s 40 [0x49a3f103f1871f8aa8fc406897c33c417c419897c404093e60bc44c2788985f0e51f880e52f86d8fc406d97c5847e2c220be1263f101265f101525b101525f10589e20112c4022d88044f1008be21117c42a2d88545f6820b6d0417c4202f8813d2f8813b2f88285f1128be70417c4362fa41f88485f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_4:s11L7 s11d7_4:=s11g7 (s11h 931 1333 [0x6e40508091010b7201cd900ce7c6d40ebaa8be962fb8b49ad2ab3fc805476a402339006200840083c8000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887dd0fb81f6d49a8f70a55478a0eee1d0438886ef0e201a74345069d0c9214edf4a8fe01fbc03587a50f141cc19c71b3036587777c8a3dc3e051,0xb8415882d101a1fc440632951ea03c89a3bc07120e416082b105420a441407d2104e2098412878c1048208c41107331042208040f86d00d3c18bc34f064a4f9207840e881c1036206840c8818102e205840a8814102620484088810101e2038406880c258a3a107400de01bb836a06c50d681a283c5853c0a74fa17ea5202c1e,0x20ac42c885810ae1f3042b085510a81fbc429885210a21c0c428084f109c1d51eba909a0098426084b1094203d82ab477a0e281a8035008491090211c42308451088210c421084110801c83f005820f841e883c107620e841c8838106e20d841a8834105820b440708c5c7d47a90ef21c4c34f869f106620c84188830105e20,0xae1bc43aa087a10f21b4032606830d7c204d6c28c77d0e2eec87810ee21d843a887410e61c8125baad1df038b087210e221c0437886e10da21b04358721a8434886810ce2198432886410c62188430886010be217842e884a105620443f90810116b7728f561e483d5077b0e2a1b1835a86a10c601a84325885c10b61c85a108,0x98112e225842f0816110b4828f5c1d643a206f30dac1a9044a8894112622484488890111e223844687f30fbc1ee83c9871a8c446002411161b0044508891110221c43e087d110c221440a8895a4547ad0eb01d0c37906d511081c6a20d461a88441888211026c88010fe21f843d887d0e43e087b10ba20d040a08a5a4947ac0e,0x586a80d4c1a30345864f0a7af51472060432d1ca3d8075c0e8c1bd836c08b111601a9c45788ae115a22b045588aa115222a0453889610f6205c43ad1ea3d7875a0de81a9431886a50c9c193445308a51148224c43d88a30d80228838188a10e661c8a00d80227c44f089d1138217c3fa07df0f761e50352089b113400ac44c88,0x51efc3d907980ebe1d783a406f90df01b6835486a9118022fc45f08bd0e45e08bb0e430882f0fee1f883df0797117422e435406330d1814f9e9a8e3fb07e10f7a1e5845c06a7116e22d845a88b41150229c43f887e0e430082e10321fd442a8fc0a3547bc0f621e543ae875b0e8e1d1437b86f50db21b5c45988b20d4c18c834,0xc45a08aa111c222446687224c43188380ff41f943e0879a0fde2330465878c0efc1c6436386bc0d561a3434186be0d5619403fc87e40f801e6435508be0e465081b106b45a8f661d803a486fa0db61aa9d917a232446407231c46308c51188230c46108c11152226044b8888110e2200431084b106e20c040d07f8108a3f1a8c,0x30f381e0038d86ad0d5a235044987239047187179186238847088e011be23783b1074b0df81b74391ba237046d86c011a0233c46106bb0d74236846c88d811ae1fec3f307c20f361dfc38d08840d581ab045a888a0e41c88d611aa1d843a506fb0db81af435f868d11a814fde9291a6234846888ce11a0233c36008ce118222e,0x79f11f023dc3c1071d116e1d903a686fe0dbe1a3836005407a2a2f1c8f611ea23d047988f211e2239847288ce118c22f045b07fd0fd01f103ce87810e381ab834706ae0ca223c04778723b846a08ce11da1f3047607d2113e227847588c5115821943b1874c0dfa1b78391d423a447408e711cc239446208ab10c81ff03f387c,0xb03e487c80f441e843c207670ea01c7c38086e20d601ac02f23f045f08bd0e45708820e43388320bc7660e9e1c00370869011f81509e7a91e423c446908d1115a2204391f622f845e8866106220003ff07eb0fd21f1c3e287a00f3c23e847c87830eca1d3838f06ff0dc01abc348068f0d5e1a3c32905417a0a38ffe1fa83e30,0x8a3435244c48909111220243c38e435081d102b40a8f6a1e1c395890e121a2430485890a121224204838906120a2410481890212021c869120023fc40e0825a0947b40f0c1ca840187ee0f941e8c3c287207647e0723f847e88c711e623a047388dc11b66c8d3115e227044c888f1116220c434084c107c20cc40108010fda1f,0x1c8e2125a24b0495892a125224a049389260bc8fc0d80235045f08bd10f8224c4160840528a3c5b3ffb6bee2fc8a03587a50d981b2c36487320e621cc031386270e49289241246248848e89211240247c3923cb76c5f24759fc054190bcfb491c0e48d891a12321c9185bb648b85fd0d6d4599d7dc52459cf921e24544]) (by decide+kernel)
def s11d7_5:=s11s 40 [0x6285f0d28be70317db062f86185b0c30be18517c0062d800c5f1c18bfa0317e2062fa19862f864312f8638fc31c317c79c7e1879cbe2b23f1590c5f14d1f8614d2fc81fc80c5f0d58bef07ef0317c305197c104793d104797d004797ca04797db04797c604797c504797c004797c704797c30479784d45e85a3f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_5:s11L7 s11d7_5:=s11g7 (s11h 848 2350 [0x4f494af917c3d9cbb9a6169958f20f929551ce2b5ecccc9f9375aedd7d79c79395a29d7bba695d346ab598731273fb426103c4f7375dbac67ee13ceb59b4de6b2126e55e7e53c80a811a40ac81ba438b0eaae95f2f65f4f456b3698ae5e36e39c7dc7b253cfcbcb49e98515ad65f1518f15ad6bef1353d37c288eb17ad6b1d6b,0xa040827ae2885f80becb369e06b79a8ae3c42e019a588666ac43608992d4d573fc72725e53cac96f25e297aa5d2d59bf2b3312b65c4bbd6629244fcadecc993e9694dc925144df0989cc9ca89f9ad5cba937d4dd519d3624526be59f4989a9199b79892a12cc9b32bd7e1359191452a659ca52adab22b69bcca4a09ec6dc63cf,0xe0e0688462b5fbacda702443337435ccd42fd409e754579c55201a05ac2fc05f60554238ac176724ab4f8ad6b5acdc576e2d8ebe26af0fd83879615ad6b0fd8b0bf13fc2fb2f735c69429f0853a10564206785550a8c15140b48168019ee8ad6b5ec4bb1aec8a5315d19bed455108a8605b43819c15502a9854402ce0338b5af,0xab41b124c288e2b58e2b5ad7f028ad7bca8ab2f896a71665c90aa462ef2ab5f0aa2a401712f4755ac55801a41773ee77e5f5d456b5ad6b5ad773c98bbafc25da544267b82d805ac2f11c466eb5dbadb1c0910100d7abd69f10cd9fda0b807dc56b5aea64dae8aa2ab85560a8e05a8068856b5db8afa05e857a25112882508416,0xd952d306734b4b552d967f8e9fc914715f96a2a5bc3505ec27392ce4906545a28870f2d7c3511d6be456bf11454a2aaa7e7a67a6ec83102b54437788a29c55d0ff64bd511571f64bd51d6b5ad62f1c563153b6515240b9146515ad6b58e3fea8938a3765676af2ca2ad80d3738a313c139e4a052a17a55e5556bec5e3fd2ab58,0x6b18b031596cf625104a1082dc1c46590ad6b5ad6b5acb48c5c2f28e55c8ac7115802a6017301ac513d532fa67ce49dd22b22d4a152ad4e1510e8762e78bec2fceab5db8ad6b5aca6316857db4c55108a8605b438a38be22f8abe9a8abe03545cdcb498d3467f855f7b4837c0fd821cb275f0d56bb718b8316a3c55e01a83614,0x6d04e70f9925d49f5083885ab4df515ae6951a78b587d29b522b1854d02e80365c649752d54cc5335516545d443b7b2a34c06882c62c4498b239d621d870220b5c4decbe9ce34c06880ac403616e48652ad4ad53e94fb5f454462b1c2a712a7c79feb5ad6da7b5517fc5158406b869f4e764fe92257dc1e31e6adf297fc515ad,0x5ad6b2529658ce1921948e566546a10ad2036c59296ea6aa9cea124934510f55728d42158c5e452bd522b1c417b0ad69da8ad67e67c8d4015a02b388552454232244ad1a80238ac62f2d6b18c0f32d31a4471a7c2b305650acae52d54c7508608aa88781a7c2b198fcdfc8e3180569e456b7a8d3c15900]) (by decide+kernel)
def s11d7_6:=s11s 40 [0x1c885788d8bf10617e20a2fc4005f8838bf134178108393c41c617c41c517c008397c708397e20839789245fa07e1ee3b0f71f8598ec2cc7e2363d11b1f85d8f42ec7e18344be19e18be182a4b6182a4be18b13c10625820c5b04189e08317c3222f86545b0ca8bed0316da062fa00c5f0c27a5f13b0c5f]
set_option maxHeartbeats 0 in
theorem s11l7_6:s11L7 s11d7_6:=s11g7 (s11h 599 2787 [0x683a860e531443f504a352963ac8f51dd23470cf53922b80c254795665ec6a408e26e70c92aa352056f168a80aa8cab3655b1d62b7051854b956055bd46a30e2b18c4ba136248c525946a30d4415b433f04f750c189e2887c1a882318884ad922d567529d6a2b600dc19ea39eaa9d2cacbba456b0d4151c57b2562b5076a7aab,0xd5218cc319075d35656b15d42a7817f01be34150351c5f8a54aa1aae4ac22c94a354068c08ae81d2a55c946a73ce266e4753342744ee9e1250a946a57aadc251aa0353068c0d1658ae615380bf00de17ea65a9eea2fd0a549d430829eab7a888091946a60d16d724f2ac6a7178a2b90742554e515e0926d5bc51a942b880dd3,0xaedd6b5f638bc5b5b095a79ec715ac7178ad66a453c8ad6b5ac715ac715ad6dad6b68e2b58e2b5ad6b5ad638ed2490515e88caabcab58ec65645a8af25a24aaba8af04b95765ec6aa0c6611f94948a3550577224aaba8c644e3e4cac9c93b2b6624cd9a93b679c94aa5328d5215d869a9c8a7929f6a89aa5ca18495855d94441,0xa6624f4a3917d3cb29ee5ccc9b336a79cf490f1b716e3cb4f727a6473ad713252624ecebd0cac95b31a63cd496ee9df26e2ee36e2df5671ff3af2d5fb9b8dbb6233f709e75b4de642564e55e5e576e4504a19752ee63cc89c538e7a25339ae5f6ede71f7179aea7cfcbfa66e5acb69852dbb37a644f6b8f15ad6b1c5e2b5ad63,0x6203af118a7ad6b709474b2d60f29ab5a499132e7c4cb9df3ee238ad6b6ad66245dc8946157acb88e2b5ad6b5b3aa37e0566a24450303821584d14acac9694f35253ccb9e8ac1860adca358b9f11ae3c56b1b742b5834e5b5793e9ad6b5f62b5ad26c6526a263c4370ad638cda7f32f2ca59cc598d22f1a9366734eb9159b4f,0x23ada6256554cf9cd2b5b56b17c538ad63b105628201fd0ad6564b4ba9bb38648e5c3242ae76b546b22d6b3b35e4e4b49]) (by decide+kernel)
def s11d7_7:=s11s 40 [0x1a0617f40a2f80d05f1da0be6aa3f2c11f9e98fcddc7e0837c9e8837cbe8037cbe5037cbed837cbe3037cbe2837cbe0037cbe3837cbfa037cbd107e2fe3f1111f9518fc6c47f105e49fe05f13c13e21627c4044f08b1fc408b2f8488fe204897e2222fc4405f09f1fc409f2f8608fe206097e2142bc4285f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_7:s11L7 s11d7_7:=s11g7 (s11h 621 3091 [0x74e6922949e52815fe51adc2be857c0308060ccfc191054bf922ba72b0d04b5ac849b9812492813a212da4dc8f191952b5969472aa5e4be9f12472b75f9694723814c5dc95928af428d6c13ec0c101813418c2d6b09ecd9c90aa192052ce4c69c8918ab37ad6ff28ac5052d3cbc9c33e25d551ad42bd81800ad6b5ac41508e2b,0xe29db3e648e52414b6531d4c958a962b51aec35d057f031e1788e2ef493812aca8515930abdf556b212b25e4c692094bb51c463c7cc49e512414dd7f3b71c45e3b34f0267cd69b53f67fc946a5b2f295acc1590d46b90d701afc22bf018e0ac6638ef6a272564b79e9256ae995974a371a8d4cec8eb5ad666256b5882a833326,0x2276456b5ac71594c56dad6b68e2b178848089ad6b5848015ac7232825eccd9ab3ee49052b94c95178e29a55c8beace79dd3ca7dc920a572992b17a8d8216000c8072328245e4cc9ab3ee49052b94c95399199597bc52b28257cbd91418194a14cd9ad3ba7e4922a5ca994ab1ca652445e3ad9813527d491ea5ba990abc11534,0xf2f3dd987a80a925c4b998335e674af38ae664e4bc9b8bbaedc5beace3fe6ee9ca9c96333e5ecb57ee6e36ed88cfdc279d6d379f4d67aaadfc89292729e544ae98b3d1299cd72fb76f38fb8ace5e772a496c19613dae3d6b53945e3fb6a31e0324013a2d1521548d4e753a1561316d6b5a695acecf638bc48a314d6451856b25,0xc1930d88a3610bf56b27237f0dce12a8241c328913a09e2afaab5a4d66b375b6d028b40a32a574510e16eb58e3c6df74c1a91b96ad2d55b956b58e2f15ad6b5b45e38ad6b58f13e9989412ae564b997532a6b48eb572451a4cd5924d56de48c5913524759b2aa25b4c9909006c2ad3cb596da932d45a6f32126a4f487aedc5b8,0x2d6f389969513c659b5b7d46c327ce3b21ccbf907fd1a44e932cacdab96aa25ca52d20ca856b5afa68274cb26a34ff75323a698ce3ea0f39f4b1eac9aad6dead4dbe5392252056d5ace6daaac26d92af27b3b72c2a8a]) (by decide+kernel)
def s11d7_8:=s11s 40 [0x4a4717c8547e38854be307e38616c70c2f8a1f8e145d1c28be3828cbe38894bf087f08717c734097c5f5117d00be97c5f4a17db0be97c5f4617c5f4517c00be97c70be97c5ed117d00bd97c5eca17db0bd97c5ec617c5ec517c00bd97c70bd97cf647e6023f2211f90f8fc94c7e2b63fd0589e0b413f4142b9cd057]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_8:s11L7 s11d7_8:=s11g7 (s11h 684 1258 [0xac35546aa0d53366a90d511aa0353c6a70d4d34735306a58d4a366a48d481a8e35186a28d441a8635086a085e6a00d3f1a7c34f469e0d3b1a7434e439a6e34d86978d201a24340867e0cf519de1cd381a6a34b868f8d11116e2830d3a89a7034d06968d1e1a20295036305816b2a6808cf418121cd371a6634b068e8d0f14161,0x546aa0d3b1a74e9b06979bb76fee6c10d7d1ae669a7235346c0a3cd801afe35f86be85e6be0d7b1af41cd791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad8ec7179ad66cd6a1ad235206b40d671a9aec71c5e6b32ddb179aca35906b18d621aa035846a20d601abe35786ae8d5c1ab6ec7179ab435646ac0d571a,0xb2e36586ca8d591a96379aee35c46b20d581a801cd941b26d7fd9b2435c06b19a69f8d91079b1e36006bb0d6f1abc355c69f33b7dce6a40d901b1e36246bf8d751adc35746ab1a69e8d3c27bb9b1c36356e6c61be9b12ecd5034d8b1b14f7b76cd897b973625d9b0636206c38d7e1ae836186c28d441b0835b46b60d5c1ab635,0x71b6c36d46da0db31b6436c46830b7634b952e94daf771e6d82dcdaf1b5ce7cdad1b5836ac6d500840c406a7e3cda91b50779b4e36986f9bfb3694cff66d235f9b460f6fa1e6d18d9f769eee6d10da11b9b406fa6cfbb774fb76cd9f3b9b3eecd9c1b3c36745fb2f3670dbb9b36979af435c86b28d5a1a981cd9a1b3236606f9,0x6eb05e6ea8dd41ba637496e6e89b37413fcdcf728b1b2ce4a6e70dcd1b98372c6e50dc91b6a36d06d90dc81b8e37199fcdc50fcaa80d61e906cda5e6c10d071a0a2e605bb897c12f6e514653172a9f2e94c6531d795503811e6e20dc373e6e10dc11b8034106df8ba21b7c1cc06d98db11b7a36f18ea9b76979b7436e46dc0db,0x63808d38047000dff1bfcecdfd1bf837ec6fd0df91bf03fd7545f736c86fbb9f19bec37d46fa0df31be437c51e6f81a6f78dee160a6f223cb952e94ded1bd83724f71a6e30deb1bcc37946f50de91bd0b7379d9cde67b9bca34206f225e6f18de20e606e3abc9a9b8c8f37846f00ddf1bbc37746ee0ddb1bb437646ec0dd70e,0xe261c4a38106f8a3ce241c4638887108e201c3e387870e8e0b1bf237e070a8e141c262da45cd062d0d92f7d4d45e70e35e70d8e1a1c3238616e70b8e1636af385470a39f384d9fdbbda9c24f738447080e0f1c1c38347060e0b1bfc34246620b9916f025143643b37946d88e0a1c1219c10381c7030e051c0837f46fe39fd79c,0x47200e3f1c7c38f47058df91bf038e471c0e3a16d42e7031706cc0d960ff4e5ce2f9c78b738ecdf3e71d15e71c8e38679fef8a9c6e38d871a8e341c6637e46ff066850cc517362de47f2e9ead2c14de61b6a36cc7190e311be438a8714b9f17ce301c5e38b87168e2c1c5637f8d38a87148e281c4e382c6fc09460d94ce6da0,0x72c8e581cae3959d9caa3950d38cc7060e531ca400f0d9ca2391c7288e491c90ece271c6637e87060e5017448f342c5ce8dee1b6e393c7270e4d1c98392c4a386d0767eae9aad3928d9c9239207238e461c8a69bce36d91e7220e431c8439]) (by decide+kernel)
def s11d7_9:=s11s 40 [0x6c5f0030ba00617c00a2d80145f083e0010bc107e00217c011c97d8002fa81f00505e00a0be38344be19e38be382a4be38b13c10e27821c5f1c88be39517da0e2fa01c5f1c27a5f13b1c5f1c50be3a517ce0e2fb61c5f0038ba00716c00e2f8e6852f8e6832f8528fc705297ccec7e38cecbe2523f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_9:s11L7 s11d7_9:=s11g7 (s11h 1055 3674 [0x3d648d51583485c794ac252436906550b060fc40d080e208722f57bcf90932565e3232b5b79f31963d6ba9240a8b49b714a5512901b4432a058207de067c07085e38ad70a74cad753b9a196e54be9ef3965665b5148352294b9530957cf8989333d9a9372d2b27a56b518f5b47b17ac715db95ca3cfdcd6d6c63c56b5b49c32b,0xfd246af6beb24a2f496c3f3478b50755ad6b57e2b598ca58298eb36784ad643292aa9db157e17185d1156b592962528369865619ea7e2ad6b5ad5fad640af192095b4d995ac9252a950b51a48acd2bc2b80ae5aab5ac3f207e00680071843a170a6ca9caade7d6b5ad6315ad69d6bc53de3923d49056972128258cbf915d19c1,0x56baf18d7d6479f6dbcfc78a50ab5ae66564b953bd6fcc09372095b2bd4b953454ef577d74650fd0072043d246b6ebe7c5b3a47b25d48c8ac1a90c7adbcd69d12d94ca0d1add1a51e7c6482ff9ed6de898f168c56b813dac2642a8acca45369564cb95b22b2215b6930a50a972a6ba8834e8f71972d516100d1043c216ab8d23,0x8478a7ca2b5c4c8c9d2a832ce92054ddb34d4e953cd5065253432b843f274b6ebe7c7b2f17a7d245a2b1b7c31e26e584c69f324729d6a36b13252d94a856adb23d63c79f11ad6132b545a7d8e6969aea7a2bd97d3c24565f29a8a6fa9e2a236ea3ca570daa10f892aaca55c9a19d725bab564e2936ad9b6a4a623c52151f3eda,0x2d664c9f4a8ba8ef4df923d49052c14ba53214cf56c5f3e975e8bac2cbb9a8db41835c1104a52ac8b2f1e7fe646514a995f3ece5f4c79a127c2a2aa922dd923949055aca252a94c953494de53d145f9fca88aa40b082cb2bb6af4aa52c094e0db21b5cb16141fa81ad01ca11009a2a84aae2c4d643a938ad5f3ed9bf3e9e9c6d,0x4e61c202b59d92d226e28e2b1d6b5ad6b5ad7531a9ad6b1988cd6b21949e52f15614f86675329c852d962c407ab58cfdc279d7ee493587977c55aca7214b61c1c3718588035e5853a118b0315806500c801680dfbbcfb999b3d65b4fe7edd4d51b45b8f1e7dc4cc968f396cdd69fcfc78a90bd32395b4f1b6ca4a84c5f4ff345,0x7530a788e429c579b1253a8a5c14e8253c38506e50e1219682c483f7036203a05c7c0519dd44a6094a111a4316062b14e8e837c0fd802d01ba209375dbac67ee13ceb3194de515abd60ac81ba07760ee848889101b9eabd65c66651ec1456b5ad6b06f420de0a60f086f008ddc0983e2595aa62aaa909ba90a78214e1acb69e9,0xb5ac662335ad00546153751cf15ac7ad242290aa32d05653a8a5c01d058b125ad6b5ad6b2b2527aca3ab032e7c38b452d18b6bafd0bf52970215442a189500dcc1b9032d845208a00fe00d901b001d215adb1cfe202a04630a86ecff10bf44cd0711400ac829e05385ad6b5ace62331599ca732bdeb9f02ace6b602fa2a5c026,0xa9c9a1d69d5c2d75852ef45c132c932a512978a71a9e0a1fc81b32c6b5abf5f062c5cb11a8894c5b75eb4f5ad6b18ad6b8054670a28ae0c58355afa64cf9907845e298ebee52e89510dce1970b578975ad6b7e960d580944a50f56b5ad6b5ad4ca292b956451cf15ac65b088c815440748499b08a45ad6b5ad6b5ad6b5d4c6a6,0x25cf56975ad75e460855e592394ae5083077aa18a53b071209d01ead6b5ade4c7aaf653e58bbca977c2e0c42a974a61a9baa81aa22a52f89520dd41ba4b578bf072c84b0e2ac5f15ad6b90958cc86a9d6b572b256cc1abdc1cbce7ac950a0f88f153cd7394bc1ba02c503fa036803a85d6b905642582941be0f56b5ad6b35316,0xb371b76d673a9ad24c3ea9]) (by decide+kernel)
def s11d7_10:=s11s 40 [0x130fd30a2ba6145f1571f8a1572f801f8e1f8c28a2f8a5c5f7c3f7c28be28a24be00344be19e00be00784be02813cf0bc01e27803c5fb03f0160bfe87e03d17c20c7e10600bf387e02717c005497c0162780044f0008be01117c02a2fb4005f0080be004f4be004ecbe00a17c04a2f9c005f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_10:s11L7 s11d7_10:=s11g7 (s11h 1478 437 [0x642088409080200641fc736107e20a8140c83ebbd2e83e107b20ca4154c4aa0f441e483c103620d841dc83b107520e841ccda0e441c4838106f20dc41b481b106c20d641a8834906820ce409c70e96d5419882e106620ca417882e90391c7c40e48138ead1d1c3ab083201c174d1d177e3fbc7e30fa6042c3d2053b87130b161,0x140e901d5e34785e00ff11f903ea01238f651e94b729e438a909a213257a1302e83f105b212e425884a907820d840d084a1093212441e08489090211e40d0842106603864239d641508d21186d08b21145d150892110419482a103a1c7e40e87570e8f34ff01f8e3e9c1180f4914f01c502c605087210c57a10a2e8421065210,0x841d47268ff41f983eac1518f661e9c29803788a092166e9bb7d8cff31f943ea812e8f4c14f61c5c85910b12bd0b0215e42b88568ba158e9bb6afeda85590aa0be85490a82bcff21f923ea412c0f4b14f41c585d0a7750a6214a42908518dd0a221424280da13e427884e909c213640a070f10892110419882d903b1c8040ec8,0x6a10d33686910d121a05ed50cf219c42ec86710cd217a42f08070e202198432c865100320d8432486410c720923904824900e1d8a3b1074910c60df8e9fea3f347d602a41e9e298437910c52188ed0c3218443056e8601b42fc85f10ba216a42f485e100d1c3e2e85d90ba217242e085b90b6216a426c833900d767489034216,0x1e643c8878907821e043bc8770fff0dfc43b5d62d50ec21d643a887490e83687390e62fca87290e421c6433485a900f1c424270834100f1d8cece931fec3f387d682a51ea029883798ba1c4433487090e021be437885a90dd206c42587360a2621b8eabd0db750da17436486690b6324a86c10d720f0400c83610d621aa41588,0x20e44185c58d07f6071c65a9bb680911052208d7a2064049d9d2c4408af3fe07e80faf054e3d4853286f6174405d440087f8dd0fe21fa43f0da1f643e887c90e421c6433885d10101c444128721104a20203b1c74a0ff71f9e3eb81530f671ea2b7298c37a10f821ee57a1ec2e86f10ba21ea41fc87a107820d83ffc87110ce2,0x8f6f0e7aa0a6814ce1be437c058e0390ea230445c88b15e88a911422264448888911021f2439486790be2026388c808910f221c4434886110b221457a13a4228838105f2096390c81e104b2078404c8088ec81d2e3a5488491081a3e33405e28b841ff23f447d80f911f0c0aa07b70f681ea63ce05330a6412a61bdc37a865d2,0x1f0e3dc07ab8f561e72344c8933a53e07211bb6af2e80b13d0167674d0ffb1fa63ec81550f5514d21be888b1125224857a2464488890912017447dd447888e911c22364468da23243e887390e621a2434085f90156bd014213c422c8389060209817d03d209840f480a90141d943b2474c8e981a402f187fd0fd21f623e48154,0x85e511352268e9fae3f587ca0f711eb029f4391111121a643588399077207c405c8998e9b226429a84aa07020cbc163c1fe01c9194a8989130225e44b88969b44a4893912c225644a85d078225244a08939119222043ec8691029202e3ffc85b105621bc427c839104d207c40d082a907520fc41348148ecb1d603f547ea0f93,0x7ec0f951ee43d6453f07231741b089d9133224e4378801907f216c41f881b109620aa2f2c8a33a2f446c8a290c1228840fc80c106c1d38450c3abd14222822e8a0113b225044fc89f3df44f489e1078227844ec896112b22544468889106f227441b487410c02054406086611392194413881f904e20543b307589138226e44d,0x4120a040b07670eb31fb63f687cb0f881ee63d6c7ad0f3a14fe1c908ab11552bd1541744cc894906c22784244848115321e043bc8a9115122a034548a7914e229aea23a43f48509040203244a074e90f5212e45308a5982545288a49148228e44ec893911c222643f086a102b2032428083a104f2080413c8158ecd1d643f64,0xba3cec8b21163172a0453609560e4c1c10330059107fc072c642a2b03744b88b11161205a4f40b5d9d68579fbc3f707cc0f751eb82e8b03a5400725222a43a8820901a20f03a7853589550e06197c2c803fd039432545e8af915e0e8ae915c22b645688ac915822ae45248a4114722786d129223c445087490c2205840688281,0x3707280e0c164c0e6ba2f45a488b15e87f90c40e85190620bd043203845a47500a8214da1c9c3828592039845648ab914a227a44bc896916822ce43f887590d7218640b880e101b22cc4458851108c20f241848289043208457a2ca4144821102e20363b3c75a8e9f1a4233445e78b851fbe3f747cc8f971f123dd87ba0f5e1e,0xc83ecc1598f61150a1ca88ad8dd1312bcba0604f40c1d9d6e3f8c7f10f9c1ef23d80542072922d245b88b690ae215a4484890116c7516b22d42e8ad114c229644fc89f1b44c088010ec21b04314817b5e80e90a4211a41e883190520be8221052208840bc80e8ed01d6c3a846910bd01fc23f807cd8f9a1ef03ddc39ebe2a0c5,0xe02092c12548c43dda8c6118b1512f73746288c4adfa8c411876bc68c311852308460c3fd5052485ef9fdb6eda0644f429883e10327675c95e7fe8fe51f680ad07b10a860e564608da30246008bf917e22fa2e8be3b6eda2f645e88bc917822ee45d88ba917420624f429483d917322e445c48b810317675c15e5d16f74ffc1f,0x407c7ff0df023507737469c8d311a55ba3486d1a348909841662eca3444fa3421e3ca6aa4f09dcd2517a89124ac072e0e5a121c24323c98ebee24b33f892a46808cf919e233a407870113cd2423382f708cd862d03c407847a49570e5846688cc9198232e7746588ca9194232646488c89190231e46388c6901f1ffc40786f80,0x223a24080701872f23a0473c31683bc34f49ba39c7747348e611cb5ba3944725d40811e70191c03634fb9c2447208e38a8a0cc647188e291c4238647088e084a6094a470024b0495237ed78d1be237a46f08dd846b08d41cfc7091bee8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a91c24,0x44a16e8361b44cc88b10bb216c438886f0e156bce142bd05c20aa421083f0e390be71c0e391c70385470a0e041be437c45b40bd6053e3cfc14e8f2f5d906e839ec618b031587320e6257141d274f281cae395872a8e541c74384cd38106f90df173e723adce5a362f9c74ef5e709a5e5b38bd50e606839c4fc7de937188e991d,0xc47b48f60e1e1c3a47ac8f51a8f491e8204238148f38bdc7b9a4c33505eb8b8823cc4795afa3c8478870c91e323c447848ed11d935001204237cc70291c1231e47808ef8fff1516256439986640800074cd178e70d90d61cf447788ee91dc23b66d1da23b23ffc8e4918d23b0d78ce1a1c32475c8eb11d57ba3a868bd16920f0,0xa2920c241639a89051209241038588008df3240e481890292042406480890091ee240047b08f591ea23fe47f88fe9022200038186d00d8c23f847ec8fd11f91518256839a0665080207508fc11f723ecd7d1f50ce1b23c638688f09002204440006fa0e06239447088c8118e353d1f423e647c88f891f01c42406070f91ef23d,0x48348]) (by decide+kernel)
def s11d7_11:=s11s 40 [0x7d8fc3ec617c5b47e305b4be46e30be32b17f00ff00c2f8c44d2f8a0d12f8678a2f8548a2f8a2c4f04289e08517d10a2f8a545f6828be80517c4f4517c4ec517ca0a2f8a945f3828bed8517c60a2e8c145b1828bf485f48513e90a2f8438a278a56f2f981b981f9814573028be4763f144765f4c37]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_11:s11L7 s11d7_11:=s11g7 (s11h 1247 469 [0xc48948118e071a4e33545ec0b891a484891ee91192222442488090f92192430478c8f111e1351e21c2c40148118df51c0e47308e191932312487890e9003345e39c3043d472e921c243637486890c92182006b7464490bb5e3385c70b1216242a4851ee9099a90912112420482dafa414483c9070e17200437d054687350b281,0x6248a4910921924224824900916123f245448a0913923e247a48f081210041c1036846c6923b247448e491c0a8e12b61cd833304020a46e48d891a923436919869190e1823c6385c8f09006204840106fb0e08239a472c8e2119423244628d48c4918069e917922e245a48b0915922a203438849148e1f2450489c70f0e1d244,0xcf9c124714d465c8cb1dd3fbd7a464487c6e5d1951c381a4c0497c92f125d24b8496c92d1a92c9dd25824ae495892a924c24a8494c92912512492494070d10061bec36886c7124f249c2a404ae87380cd0165820204e654934926124b22be49289248e4b249038648028df519ac2f649238a8f12b81cdc333859508061399524,0x81310081c1434a466b8be117141a79524257839d0669080a148dc9119235244247e08fb91e623b6d7a01240988040df71c1447388e3119a23306f69faf48d89111dcb8d1991c4649a4934126724cc4994932126324c4498481290071c1234a05f00a910e7277117ebce1c0d2342466488090d11f623ca47d48f21b57a04a401d,0xa08940928024fe4030805900a1bfceca9412be1cf03350598080e077474a8d3d27e24fa49f093d9a70a100b03c649e9ee939926a0be9309250249048f090e920e241047f48ef8e382014ec4a72352ce746127924f049dc93b0749d493a05e9398e1c201237dc549873b0b2e149c8938927024ded79c4649b8936926c24d649a8,0x3e244c486c8ff91e923b838e4806100b23a4471c8cf118b1d864a8094f929e253a4a7094d929a1b46363c6950cd817c42e2c2030529925304a5c94b129525283854806100a25264a48948929024d64988348f491291fe23d038e86ff11d1095046a88ce9a755928f251c4a34946128b25144a249441287250c4a149421283274,0x6095a12b3256466d52b11c3c4ac49561a940129a204e37fc95801e57b9a582f902cc81de24da6c152641dd64abc9571249244e47a884210271ca837fc25491ac255a4ab093f8670f12ab2554475c8eb3dd2a924e8482483f0e6a351ab25504a9c95312a51a5633645f18b8c12c01cf495212a31c2637f895112a124d8498c9d2,0x4b2c96512c925904b1c96312bd25624a0894d90281c0034b45f292c52588d7a5864f6a5844068914927b1c3a4ac40f392c17ba4ea49b89329228241447ac82e10281caa380025511ae1db24b0095f92be257a4a040ef8ddb654928da0aab746b495e35e3387495d92ba242c4855ee95c8e4b353d2b8256e4ad895a91f024fa40,0x891490183524b245647b4871100e1cac383825611b225ba4b7096d92da25b24b5896a92d825ae1a79c444b5871092d5258c4ac8941900d7693d92d4349610cd62828969bdd27624de4998915120b23d8437880690e125a44b4425591b1769faf494cd9746c1cf8fb4b4096792ce259a497092d869fee96635e9291b2faf6a35e,0x7812ef25c84b5496392b3250a403c54b07441ba4e26c55268249848b08f71b42d8807bb12b48d9adc69e71012e41c3e4b5493e92ee34a2725daf742e497612eb6bd2ea0d2e927a5d04b9071092e725cc4b9471112e525c84b6096b92e325c44b8480c121425c06a54a4a108070e0e25be1d2dee54a874324e06e1526722be4b7,0x30526084a208093b4c0c54c07467ba604d7a7a4aa49049011b4048af4c0425791b526004bfc97f12fd25f84bc097792e525ac4a9894310101c1e258833612fb25f4d7a5f24f387c96b0e2025ca475497c101a25ee4bd897a874d25e8f749dc9391269245a48308f790bb2020395c70784ae236840688a292f323e06a5e44bc49,0x34987b5e97f12fc25e24b9896d92d9261c4c35af4b2095f12b5255a4a9c9449287202640447080e0126184c2c6970cda17da2e3454c8a9712c61d1c3a2866d26144c249e2cd040803d63a55256249a4908917121c2422480c8f891e023ba4458809901122304c2098393061e50384070091d3096047208db119f23184bf496d1,0xd1f33698b9a98b1315279740c425991b926004b7494610167654d87491c464c50989925a353122622f74c409faf49609221205365d0167625911b827ebd2ff25e44b9c96e12c9256c4aa0945928a202a40507088d2f17dc2a683a41dc1ec24ae490c917921e2424483490211f236af405480a39f3844258868db91a03b9c4644,0xcb436606cb0ed00fc40903e22a885508768081407b499603d32b26544ca499413271c4838bc819904505f20be0992b3a52016749933a992932426460f3c30a0613679fe96592b8253a40c9da7ebd23123e86cba064ec4b42374b71a6444c849903dd31f3531e27a63a4c7096512b726366a6344c6494e103177ee98c35e9180d,0x9a5934a03f026884d08e3726924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a1c6e49e88198e242672374ce099b93365ba66a6d33427d3330a6a61544c60e25d02a1100820d5332079a642fc84dd09b90a6a19b825d040b03de07b99c2f94ff0be0998933025424a448228e2f1a624cbc5fa932e08764,0x26504d8093d903412ca1d51d8b3e10300f98e55178e73d907726be4a503b69b4d789ae903426a44c9c9ae05f38f09ad935a26b2ce9ac135725444a4c8230e30154607c09ab05f4d549aa1545ec6cc0d960fc1f207a6a6b74d491e7183a823134f7617d339c6e4a483b4859e1cca9a893501e94d3d9c2f905f04d382fa69a4d30,0x38bd36d1cd64db08a2136b1c7649f081a8e250be9b5136926d04d9c9b30e421c82ed3651c7e40fc71e936426c64a8c94a90471c624d885fab399ba2e40552076e34ea9b08e3c26c24d789ae8e251c6240d48239350]) (by decide+kernel)
def s11d7_12:=s11s 40 [0xd1b17db09e97c4edb17ce362e9c6c5738d8be507ed8a15c2847ed8284bf887f89b17e50fdb4a2eb6945f6c97a5f0f91f87cb62f8c0d12f8678c2f8c0a92f8c2c4f04309e08617c6222f8c545f6830be80617c4f4617c4ec617ca0c2f8c945f3830bed8617d144617c622797c29c7e14e30be4d23f184d25f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_12:s11L7 s11d7_12:=s11g7 (s11h 712 4974 [0x25c1d561072749dea3b9138be4a43cbdc93c147710be4e4bdd915ad79c5672604e3c1feba329c4c87d4cdf153825983aa866f08b4010340fa00f82d39c843904b3514e15cc14e3266ea71f84e3d19bc2e4455287701a621ceb1994c9c9c4c38c84e4e3b67ab962a194732a67489ecb9ea9cbeb714dd51dbcbced6449c7615e71,0xac949b949976d52aa03bd05a203ec6dba92edaa11935cac5f138f9f361d47b38f45e45040e7d21569d73338fc2b5eb4aa2456133900b49acd1453e975b538d420feb39a662fe455387790b4207d51aa89a9d4d4a49995f272a0e3561cbaca8430af2b29a4d687aeacad4e72005ae51ece3f0954c1de020700f909d21cedc3175,0xbbfa9c5611d899ca9d0eb03c44b3958715ae35df14306108a27213e6b654155e89d323abb38d5939ad71a902a31df4b77221e22fb65ff48bed58be3be338b6aff92b5aee7933d29a5325465779538d869a0bfa15521dec20780fa2c5f138f48e6b48edea2b38f85e41ff0e7653066449caa38d9a82ee2a124b7ced6b3428c695,0x5a30820080c07db1ce89fb241a9e5038b42fecd5e617a75231430813ca59aad5955dc9bb23ae3388bed8be5c9a55c4c94a6caab2f24a7160a9e0eb46ce571c58c8579250c1c4caac5f1ece417cc7975c12fca8ec81ce78116b3b2ee54e51d655271d52454e412f0ce29ce272605f15ac03a084ce420a4fbc92d62f14a291aa88,0xdb958a9d79c56de68cad52517f388f0c6d65ca3557d4760365ca45390c9f9fd99693d27e59cc099b36654355815615e7d7ae538b869b0c0315401d7c3af05a404080fdf3de7f4908adf3e71715fcfaf5ca1848a552e943ce430bfd3412b17d94bf99936254255815625e797ad538b4b59a6a33806010b92153e259c3ae875b2c,0xa436906c90ce1180e15904e595642ac44b50821104019c82d28412040a03f4b59c7ae615a72602627312094558081f44cf484ce3f77ead17804c39ad8fa8e442f80a315ad6b5b42280318158bc4aae0ac8270ade63ce5555ead4ed10e0c5809d186a2abc40f04dc09b6062c07e056556848252c2280adaee6acab0a2f8f0e6cb,0x82c47e10405e39cf6b794341095cbf0ae4d44956a25b041586730828081cd892b2471594e669a56c62b1abf029c8c33886040ab412d6209041185a60826081807f0dedc5b39a822fabfde512ab82b59993925598822229712d38f5d8aeb2a664aad0ac5eb59eaaab5af4f55909117c945157f94a72e849259216495f254ed31d,0x16d12f3bca8fdaa91804c15f6a24715acb75fa556b999195727270ab6105a169cd082810484ea439932b2c15945f894ed40bccecad4c9c803879f0a9caa30243180]) (by decide+kernel)
def s11d7_13:=s11s 40 [0x26c7e13650bf28b13c14a27a2945f4128be525174a4a2b94945f0b91785cca27967ca279c1f85f8fc2fe517c3247e19328bed87e37e3f381a2573819e5738589e70113f80fce702f87f8fce07f97ce222f9c54573880ae71017ce142e9c285f3928ae39a3f6c1525f6c589e09b13c1362fb6545f]
set_option maxHeartbeats 0 in
theorem s11l7_13:s11L7 s11d7_13:=s11g7 (s11h 537 5202 [0x505962d785aa044c08702bfc9402c54959a0adaaa0cc3b680162b48ae7c99cbff2b4471a322662b60bfe29dac2af410a083d15741fb6d2531aca4998bff2a29472d65b4804c2ae441806109b5fd59159e9252652b5cbfe29daa59a93927e53ccf2aca60c9c9e1595702adc417882e0b500848275a74d891688eba44acf6ba5ab,0x8613f2b36bcf9dba1cbd475f4e2907a5ae264e504c093b5506e00581397cf3d992939507a29c3a15accdd669cecdbc3944d5d0541ac8349bd7ba0a83b879f20d455d162d5821d084f279da8acee6625c49cca8350e1d20ec3950c628805813989d2ab792712b8ea8340edc1c305ad7d9aad66cab7ca8338edb0ace4e157c20d0,0x10ac3108c1c83f09f43dd5df541f0770802c0ac02c09e8aee2a0f63b80be402604ea68faef0b932525e4dcaf9932d9eaaeeaa0e23b7cca43294be69b8c11158020dc2d805ad044e087c01606653d9f4ce48058a932a4f6577950701dbc15b3aa564d4a595133a4f453d96a0541bc8368edd157e20d82d6021e0bd60198c4a393,0x46afbabf0a8400e650be725855e8400ac61088210c561962d9022c0804c59c7e6a0aa5c89213daa90926d471178f68a535f64a26fc496517d005157a0fe39e827f2d18b46aa0fe3b907719642304ac51588210842085b1045600982b38fc82a9ab39ac13122d5dc912a71e907e1c98f0d462f1080684500630b3d15de541f477,0x999f69724b47a74e53ccf92095691aa1102b204251a117056b89dcf266f2526654c9cda1414ba480515a34b032a1123b980131693e99c92054562f5d992ad515580150871dca2b1c42485b3045a5a28a8431a0132bcf4cf4952a013051454214d17f4cf48058dd14e5f3f92a54e3e1c3a421072a0dd653b71c45eb6d3ae84db9,0xb4cd61f542387740ace0ac8560ac7141c1920c4515a22b4042686770a0e105c11f023d2c8c98123068566848540c7e20a8c1a159e19d820b023c2d6b3dd293aa1162b2442585b40c23b046800b1ba4cca39ad1554b4939b82831cccbf5804c009893499612542287738c4a99178f190098d1e9]) (by decide+kernel)
def s11d7_14:=s11s 40 [0x1004297f60ff6202fa04c12f8708fc385017c4f5117d009e97d52c7e6fa3f28d1f9668fcdbc7e27688be804ecbe88e3f37b1f8de8fc6ec7e67a3f281a2570cf2857281525f28589e08a13c1142f94545728a8bed0a17d0142b89e942f89d942f8568bc2b4a13c34ca13fe0ffe142fba1fba285f2b5285f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_14:s11L7 s11d7_14:=s11g7 (s11h 649 833 [0xa611465228853d5af48a4a7a39f3bb09d813af245242448480eec1b4a36506718c1329e653c8a78885629e053bc56a8ad412de214042786780b6a1060802c80aa7714ed287c53aca7614eb29904eb070f0e55275c423c60d94ea10a82b4c42714e929d039eca7394e728ca538ca698ad2204a60494e629ca8fd0151d4e429c61,0x21261d5100bd50f2a1c6f5e96110972a1ae7cce418282b5c4b8085310a416d820c8ff58fd4ace2a18542ca8515092a0c53249d890922a10541ca1f15061c3c425472a8c1c15ac214456695052a08540ca73946622be539ca7214d42a0454042f5400a7f94fa29f24b7870d925429fc53f4a7e14fb29f453e496f14f829ee53d8,0x4702dd041a1e2b1f2a9f0386ca3d0dea8d951a2a32ed4f70e6f5460a8bbb53d98aaaa2c17a7684b1484d0eef15b421702dc8fc55454a8414cb27664b1084c8eee18422b6442d85b81faaa8214e90ea6b15142a2653289d912c321303bb46100ad810b416dc7f2b3e2f540ca7431551d4d52a245444a8714c328cc4d6c9611094,0x4d802f5420a9915312a6054bca97034429c253686f54b4a960753eca95952a2a524ed8963909c1de22b7456e085f10bc16ec782aa2a544ca8310ea29f453aca6c8dea9415272a4c39b451415252a48548ca91316553e4a909095289e5480a1f13ac2a3ec7554522a1c4b78a8f143e276a4b1884d8ef02a3a2b6c4b8885d0cf25,0x4c3bd4571086a0b7e3b14737aa7854ec9dc92ca214a3bd06f54e857088690b7c3b5471d4fe287e54e4a9c15372a6c54a8a6693b8259242787798c2915c021882de8ee567d51229fac5554e2287e1d5352a5254786f5330a1e93b72590427477915342a6634e06140adf15bc218443005bc1deaa2f143d2a22542488a94fc29d8,0xa941daaa495452a904ef496810ab1df217aa8e5518aa2b15551389de12cf21543be0aa21518289a4b3896690a81d042b99d90dc21b42e08ea517c5eaa19b3717d5e8540ae42a845504af17aa80376c5ea9f9517289817d25c24b6579dee54f8438153d15ca21b043585c01d6a2f2b9043813bb2598429c77b0714949dd12cb21,0x702e283602ab65568aac95522aa2553438d5582aae1c6aab1555278242c8317aaa8554caa931b5546c9e010b10d55177cf8bd51a1ba708ec685810af73eaa80ddbd78c5fcf90e819caa574154f2a9cd78bc66edebc5eaa6bb54646fafe7d3bf215c42b4aa608767643986732a77c42b032ba043b072ba473aaa8854fc3b554b2,0xae82ba84b988790cf617282e4041d06b60d651daa8f451b8ab995721c3e437872595702ae251b8ab8156f06c055b4aac85c906b455b8ab688930d7e55b0ab5956a0bd5692ad0559c38d7c18f0631151c28da5598ab285c62ac80d84ab195622ac24f0896990b31df427fc4ff06be0cf4171c1ac15602abe5578aae889328d855,0x5618ac2958428de55c0ab7155a0b960d74ac1958228f451bc70f90de20ee55c02e295812b0055fca6710762afc55f4abe157b2ae255e9af4b50abc95e83a8e5f29085558aa494ce20ec4d689ac92d420ea3bf077d8da61b2c339462895782aee55d81b095752]) (by decide+kernel)
def s11d7_15:=s11s 40 [0x971f84ba22faa2c4f04a89e89516d12a2ba2545f683f403f1231f891aa2f8668fc335517c60c7ed088c9e1122f681124f68589ed0113da222db4445f68a8afc87ed3917c3b47ed03b4be3823f401525f40589e09013c1202fb4405b6880aed1017d10fd0222baa1fa0545b40a8be10a3f]
set_option maxHeartbeats 0 in
theorem s11l7_15:s11L7 s11d7_15:=s11g7 (s11h 560 5511 [0x67644a67210e222176395c318887c57f0d982f1ce7a22bc23d0233afd50ba12ea21edd8b9a107c1b2810714c7100ac135594e21216c39a884b871af950b57cd148ad6b898ee946d522571d5c8542d07228da71b2e33986290aeb12e821e833e05cc083c0d781ae05e231c4dce1b670b6e8caa40ad9cd635d75eaf42d022e316d,0x72090d51cac179d6d05431877f88840ba81c36f0ba26ed253f2c642601593dcc02b26eb69aa17e412ca7b22011e45d006d237c4c4dcd6564b48bf2395355b456d3542f877f172529c9492ba5bc9c9e2bb043f887e14188733245cf06d011ecf559a95922b5ad6b43043622a1782d2a6487d3e917381b396b7496bf542f477eae,0xb8950ce1e080090d2456c2627702a19aec7632b89b4d24a9985957259756df5b8550cc21943c0c57a0aef111a22182ea836b07f5c96165e7cf030a2be33145f971436f2d6b59c989daea8658e5d44ce565b6a72096b33f24c2bdcbd1aa192431c3372616dc5f7b95b4358cbaf3e577088506d41744d5ad65642768aa19045102,0x81bb0a1c06e46d2ceccb4bf6b70aa1b63c242f009039cd848bcab55e95fc5b8950da1e102bd457908901118175c1b88e6012134f4cbcbfab71aa1b23c1cd300acd34f2f3213d6aa236252625b7f95ff5b9150d121a03c186e48c30e5788af01110221c2eb03702c0243294d22012166425fd5b8950cf1e0a00902ce766565fd5,0x52c16a86e8e640cdcb552f14e1879cb6e7261a75d7abd0dd15ee22481ba05da356b2c959b52c94e21216c8f393425d9315c591c6df8bc5095302ad8ebee5557a12c39ec632dbf4254c02cc6b322dcaa84b0f0c1e162be457b089a1122586ec1176c1b996015858f529d4e21216c29d5e49cd409aca657e96de5437078507176,0xd57158616fb5439c8730af81130225c2ee837b0048512decc94cf2a524ec9cdc28a486402200561980563116fc54394fa7a656634aefc5438c44b05dc06f415a1d415dccb4c3915c1cb792a1c83c34015965399c691780489b28a20e5d1c8238808710e563199b2b329c3e4378725907711261afc02e83790ae5c96aa5e2ac8b,0xb889706543b47870728a84710c710bc415870a15945425e044f889e0bca17901be010b0ecc63112ec178421c184977113a178c08516b09a8930]) (by decide+kernel)
def s11d7_16:=s11s 39 [0x3291f9b18fcccc7e50e3f3db1f8928fc67c7e28e3f10b1f9ee8fd5347e6fe3f2651f8d78fcb247e085e0866c9e2a6089e0b713f30227821892789082278cd8fc54c7fb87f987e2423f0a9445f44589e09113c1222f8588bc2c5113c435113fa0ffa222fb81fb8445f32f445f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_16:s11L7 s11d7_16:=s11g7 (s11h 685 2292 [0x54b06960c299e4e4c2fa6f04514a46960b73e78915582a96533c9c9937825ee4bd887810ef1e2436a06cc8ce718ac2be84bca9cceaab0516092c100e14b039606616b86288440dfc1bf010c2c0a579c72112f31cae4bd487716040706c35437d2c065808aca95c61cf45804b0095fd2bdca93872d86b4656002bfe1d5fe2bfa1,0x7e284e10a1c49de2f0090b0916020eaf8161c2c365868b0c95e22b8e51f49ec91d521e643c8351f4d8be9ec90f52946e7cda91b3433a062b8afb12f4a533a2e12a21183820702c4956182c2e5858d5854af492f821e2390887a0e57614a1c031355850b0996122b8e58048af16012bfc57bcb0896102c1e5838af415e12b8c56,0xabf8565cae495ec2b2c4f7497f12fc21f23c6078b16232c442c0057fa64cd9c15438c2b5e5658ae596212c40587cb0d1615222a583cb0291e03d957ecafa12fd1e2e5878b0e80242c32583838bd3dc25f643e078a8afe4e9c19438b2bd6565c9ed92fa21ee3c5057ea7ce0ea1c507584cb0195f12b2e57a89ed12f921ec3c4c5,0xa1c883900bd6322c6258c0b17962e1bebd5e88130156ac5a58b0b159b58a8b0e95a86bd3032a5851549c1938226063c7478e05eaf58a4b1403932c4e2c205811e4c49bfd70050e3c1c705e3e02a1c993df2604440478d8a4526003c68acb96262c4a5890b0e16110eaf693de25fe43e878c8b014b9c11438d3bc0242c3658403,0xa99945a27ce4f9898591081e463c88b1e163b2c740e6cb1c8b0c160c7730a45eb1aaf85be54397072c1d3e52614441c790963816162c142fdb4b7958dcb1b1b4b791efa50e6c9f21309220c3c80b1a8b0a16084f8c98291051e3e178bd5aa004858d0b19945627c44c108820f1e2c3c56a4a9693e127c044087408b03439bf95,0x228b2565c2fd5ad0bc0242c9e5938a2e13ea261a4438793164d2c4656b0b26953428b64fa49f4130c22123c94792163c161a2c1cea60cac70bd96f750e641cc164c2c965928b2496482c8e5164b2305fac8a388c98611162212d7ac7817df4ab2216432c8454c8b2096402c7e5888ad58e232616445888405fac7c58f4b1e15e,0x8a9c931322484fcf8bd6252a704968d448c89116551bb62ff3e9d5c8748bcd5ab2a16530be2f58906edaca417f9f54dca301312262244848900b0e2a9592b289650074c4f78a87464c4088f938f79a874c5b3792ab2e56bc3a87e51787218e23222c3ca02fb056c256d2de405f074456b8a2e93eb261c443c793963d2b2e1d53,0xba943b10bd53b2928376d3f0263645cc8b90b121200bad5a1d603ab0bc02629285998b3293172cc8598c795aee56acc4598401605eb30165f27da59788bc965d2cb8596c9f7931a263245c48b80f2c2cb459641d71658162223fd762ddaa1d503a90bcb10120c1eee50eb8a9d13ee263045bc7949314224a4e01596262cae595,0x2876e17a92c4fd48bf0759e0b3b8b1612146876859d8b3a967427e84c808be8f2e0bcb15121259cd73a87664fcc98f917c1e5a17aa7852546eda7e44c748bb91761628ec9041206ba543b2005617ace459c49f696702cde3cac588166e2cda00902f59b098b966b22f259a8b3493f1263845d48ba1668120c599c58989021202,0xea4b9322230059f8b3e85e486167c5caa1dc0717acf659e8990917f2cf2242d73]) (by decide+kernel)
def s11_d_7:=((((s11d7_0++s11d7_1)++(s11d7_2++s11d7_3))++((s11d7_4++s11d7_5)++(s11d7_6++s11d7_7)))++(((s11d7_8++s11d7_9)++(s11d7_10++s11d7_11))++((s11d7_12++s11d7_13)++(s11d7_14++(s11d7_15++s11d7_16)))))
theorem s11_l_7:s11L7 s11_d_7:=(LA (LA (LA (LA s11l7_0 s11l7_1) (LA s11l7_2 s11l7_3)) (LA (LA s11l7_4 s11l7_5) (LA s11l7_6 s11l7_7))) (LA (LA (LA s11l7_8 s11l7_9) (LA s11l7_10 s11l7_11)) (LA (LA s11l7_12 s11l7_13) (LA s11l7_14 (LA s11l7_15 s11l7_16)))))
def s11_x_7:=toC16 s11_d_7
def s11_d_8:=s11s 34 [0x688fc33c7e1523f2c2f042f043f443f543f683f403f13d1f89d8fca0fe50fce0fdb0fc60fc50fc00fc70fc5f47e2f63fd03f0df1fc41f8838fc30fc23c7e207fa87e407e1323f243fa83f]
theorem s11_l_8:LevelN true s11_T 8 s11_d_8:=levelStep_fast (nx:=s11_x_7) (s11h 935 81 [0x67ccfa932d63f1178ad6b58eb2a5457fa47670260c8ad6b5ac5f8ad638ac5fac5e2b5ad6b5ad6b5ad6b5ae2c8f4915ad6b584fa6335ccd4cfa91d6b5ad682456b1d6b5ad6b5ad6b5ad6b3723fe8c88bc56b5ad6b5ac7e98ff7f22b5ad6b5ac715ad6b58bf58bd6b5ad6b5ad6b5ad6b5ad63fe3e33587e3ad6b5ad62fc56b5ac7,0xe9fcc8c9295ac5e2b5ad6b5af27cf949452be664d29f1249a990a6aa9e2a892a86aa92a10ab58e2b5ad62f1d62f5ad6b5ac75ad6bd9aa9ad253299ea90a8bc71fd237a4502513656a69a456b5ad6b58e2fd62f15ae14e995ad65ca9d2ab5ad6b09c4c67f8eb27e494aa7ba8b6b5ac5f8ad6b58e2b5ad6b5ad6b5ad6b5999a134,0xe27cca999b33a45ac5158eb5ad6b5ad6b5b797138e724ef9ef242a924a57a96aa6d29eca952a70aaa2aeaad32b6aa2b17e3af17ad6b5ad6b4b29a4684d1915554563ad62fd62f5ad6b5ad6b5c4d9cccd6b584d548cd6b3326a4dcb7957bf99b36a7bcfd915ad5b5158e24ca934a5aa9d2a7529eea89aa68ab2ad7f5ad6b5ad6b,0x71aa84fe63315ccea7734d3167ec934a2ed28e6629eaa8faad2accab34af5abd8ab5ad693a9dcc566e5d4f2923d45eb5c99592aa2b2894aa53154e25431529555956b561d5a857655bfb34a2b1d6b5ad6b5acfca094335e6c4904a41a920a4c294ca59a9a0a6b29f4a7daa2eaa52a96aacaaeaacb2b8eaeb288be2f15ad6b553,0xfd92d54d255ac5faa8acf2b9ab0fa8e22f5ad6b5afa7f32129e544b799d3b64a553094e053a14f6540d51e547d548559d59256a55c157996135efeb17e22f2d2d256472ae9cecd04a1917e5563ad72a28acc4ac95b2fa6ec92aa592a70ac12b62ad92c06b022ac5f88bc4a4af34acb451472925bb511c5ebc99f95adacf695ad,0x5a10ac9a88e2fd62f149939584fe63315ccea773a595656a98eab5537a7c492ea67a9d8a2d628eb82ae2add2b76af52c4eab5a4da6f3158bc56b89fccf4ae98d31e764916a61a9c0bee56b3b94fc541151f54d9562560d5ac57155795158eec2bfeb0aac7eab2d326724906a5da9b0a2fd5e56a15d758a556b1c45eb2130e6f4,0x589af95d0921549e52f54f55449562fd9256515dc577947117c1cb25aad793d9f4cdc9c9572da5ecdc9e724c296ea77aa18a972a6caa8aad0ac82b6aaed2beeb05ac68b242ce8ab17e22fd9a89c9989332b379566628b86ab1c56be99e93f34f2bb979396784914a54a9c2a7f2b04ac1ab98ae6abfab1d28bc7662724ecac935,0x2115b5952a6429e6a8ea8bf1c45eceabb4b0dacb0a2fc8cb89b72482952a642a00a8eab3cacfabd0af4ac38b2caacd6b1c45fb3352a65a4d79d53f648c52954c453f15195551572566d5e5586165551c45feccd4a99692b17f56744a7e452946a6129f4a8baad50556d56e560959756655bf57855e35805562f84963c593d67c,0x6392295b2c54d053ed525517ed32bc6b122cc2ab58e22f5dd9]) s11_cfg s11_l_7 rfl (by decide+kernel)
def s11_x_8:=toC16 s11_d_8
def s11_d_9:=s11s 1 [31]
theorem s11_l_9:LevelN true s11_T 9 s11_d_9:=levelStep_fast (nx:=s11_x_8) (s11h 19 81 [0xad6b5ad6b5ad62fc56b5ad6b]) s11_cfg s11_l_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L:LowN true s11_R s11_T 10:=lowSearch s11_B s11_l_9 (by decide+kernel)

def stop_T:Nat:=0xdccaf8ca500af00a
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,36,38),(2,1,5),(3,1,9),(4,13,29),(5,6,38)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0xcccccccccccccccc,10,[5,2,3,0,4],false):=mkSlice (w:=2) stop_B s11_B s11_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xcccccccccccccccc,10,[5,2,3,0,4],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact stop_s_0
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[1,3,12,13,14,15,17,19,28,30,33,35,38,39,43,44,45,46,47,49,51,54,55,58,59,60,62,63],[0,2,4,5,6,7,8,9,10,11,16,18,20,21,22,23,24,25,26,27,29,31,32,34,36,37,40,41,42,48,50,52,53,56,57,61])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,8,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x10000000,0x40000000,0x200000000,0x800000000,0x4000000000,0x8000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,4,16,32,64,0x80,0x100,0x200,0x400,0x800,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x80000000,0x100000000,0x400000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x40000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x2000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 1 0xfffffffff 0x1000000000 (ofL [0x1000000001,0x1000000001000,0x1000000,0x1000000001,0x1000000001000,0x1000000,0x1000000001,0x1000000001000,0x1000000,0x1000000001,0x1000000001000,0x1000000,0x1000000001,0x1000000001000,0x1000000,0x1000000001,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffffff]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_10:=stops 1 [63]
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=[]) (stoph 0 1 [0]) stop_cfg (LevelN_nil true stop_T 9) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 11:=lowSearch stop_B stop_l_10 (by decide+kernel)

def T_raw : Nat := 15909802181449674762
def wit : Circuit := ⟨[⟨.and,[0,4]⟩,⟨.not,[6]⟩,⟨.and,[7,3]⟩,⟨.or,[2,3]⟩,⟨.or,[0,2]⟩,⟨.not,[9]⟩,⟨.and,[2,8]⟩,⟨.and,[1,5]⟩,⟨.and,[9,4]⟩,⟨.or,[13,11]⟩,⟨.or,[14,10]⟩,⟨.and,[16,15]⟩,⟨.or,[17,12]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 5) (p2 := 13) (p3 := 29) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127196__k13

theorem PEqualNP.Outside.V_meta_127196__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15909802181449674762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15909802181449674762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127196__k13.upper, PEqualNP.Outside.V_meta_127196__k13.lower⟩
