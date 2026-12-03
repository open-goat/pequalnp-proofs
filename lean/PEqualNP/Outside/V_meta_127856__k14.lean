import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127856__k14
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
def p0 (z:Nat) (l:LN):B:=l.any (Nat.beq · z)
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
def v1 (f:a4->a4) (a:a3):=h9 fun r=>c1 (f r) a
theorem v3 (f:a4->a4) (o:∀ y,∃ x,f x=y) {a b:a3} (h:v1 f a=v1 f b):a=b:=c6 fun r=>by obtain ⟨x,hx⟩:=o r;have e:=congrArg (c1 x) h;simp only [v1,j0,hx] at e;exact e
theorem v4 {T k S} (h:b3 T k S) (f:a4->a4) (o:∀ y,∃ x,f x=y):b3 (v1 f T) k (S.map (v1 f)):=by
 have vb:∀ d a b,v1 f (a8 d a b)=a8 d (v1 f a) (v1 f b):=fun d a b=>c6 fun r=>by simp only [v1,j0,c5]
 have pp:∀ v,a9 v->a9 (v1 f v):=fun v p=>⟨fun e=>p.1 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c2]).symm)),fun e=>p.2 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c3]).symm))⟩
 induction k generalizing S with
 | zero=>exact ⟨h.1.map (v1 f),pp _ h.2⟩
 | succ _ ih=>
  obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,hf,r1,r2,nr,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,vb] at h1
  have ni:∀ x (l:L a3),x ∉ l->v1 f x ∉ l.map (v1 f):=fun x l hx m=>by obtain ⟨y,hy,q⟩:=mm.mp m;exact hx (v3 f o q▸hy)
  exact ⟨v1 f a,v1 f b,r.map (v1 f),d,u,v,hd,hp.map (v1 f),pp _ ha,pp _ hb,fun q=>e (v3 f o q),vb d a b▸ni _ _ hf,ni _ _ r1,ni _ _ r2,a2 nr fun _ _ _ _=>v3 f o,h1⟩
def v5:Nat->Nat | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360 | 3=>280375465148160 | _=>4294901760
def v6:Nat->Nat | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760 | 3=>71776119077928960 | _=>281470681743360
def v7:Nat->Nat | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495 | 3=>18374687579166474495 | _=>18446462598732906495
def v8:Nat->Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def v9 (i v:Nat):Nat:=Nat.lor (Nat.lor (Nat.land v (v7 i)) (Nat.land v (v5 i)<<<v8 i)) (Nat.land v (v6 i)>>>v8 i)
def x0 (i:Nat) (r:a4):a4:=if (v5 i).testBit r.val then Fin.ofNat 64 (r.val+v8 i) else if (v6 i).testBit r.val then Fin.ofNat 64 (r.val - v8 i) else r
def x1 (i:Nat) (r:a4):Prop:=
 ((v7 i).testBit r.val=true/\(x0 i r).val=r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\v8 i<=r.val/\(x0 i r).val=r.val - v8 i/\(v5 i).testBit (r.val - v8 i)=true/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\(x0 i r).val=v8 i+r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=true)
theorem x2:∀ (i:Fin 5) (r:a4),x1 i.val r/\x0 i.val (x0 i.val r)=r:=by unfold x1;decide+kernel
theorem x3 (i:Nat) (hi:i<5) (v:Nat):m4 (v9 i v)=v1 (x0 i) (m4 v):=c6 fun r=>by
 simp only [v1,j0,n1,v9,n3,Nat.testBit_shiftRight,n2,show (Nat.land v (v5 i)<<<v8 i).testBit r.val=(decide (v8 i<=r.val)&&(v.testBit (r.val - v8 i)&&(v5 i).testBit (r.val - v8 i))) by rw [<-n2];simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (v5 i))]
 rcases (x2 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
 · change (x0 i r).val=r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [bat,baf,bof];rw [h3];simp only [baf,bof,bat]
 · change (x0 i r).val=r.val - v8 i at h3;rw [h3,h1,h4,h5,decide_eq_true h2];simp only [baf,bat,bta,bfo,bof]
 · change (x0 i r).val=v8 i+r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [baf,bfo,bat];rw [h3];simp only [baf,bfo,bat]
def x4 (l:LN) (v:Nat):Nat:=l.foldl (fun v i=>v9 i v) v
theorem x5:∀ (l:LN) (_ :∀ i ∈ l,i<5) {a b:Nat},m4 (x4 l a)=m4 (x4 l b)->m4 a=m4 b
 | [],_,_,_,h=>h
 | i::l,hl,a,b,h=>by have hi:=hl i (.head _);have e:=x5 l (fun j hj=>hl j (.tail _ hj)) h;rw [x3 i hi a,x3 i hi b] at e;exact v3 (x0 i) (fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩) e
def x6 (T:Nat) (l:LN):B:=l.all (Nat.blt · 5)&&Nat.beq (x4 l T) T
theorem x7 {T k} (l:LN) (hT:x6 T l=true) (s:LN) (h:k9 (m4 T) k ((s.map (x4 l)).map m4)):k9 (m4 T) k (s.map m4):=by
 simp only [x6,ba,ae,bl] at hT
 have hp:∀ (l:LN),(∀ i ∈ l,i<5)->∀ T (s:LN),k9 (m4 (x4 l T)) k ((s.map (x4 l)).map m4)->k9 (m4 T) k (s.map m4):=fun l=>by
  induction l with
  | nil=>exact fun _ _ s hs=>by rwa [show s.map (x4 [])=s from map_id s] at hs
  | cons i l ih=>
   intro hl T s hs;have hi:=hl i (.head _)
   have s':=ih (fun j hj=>hl j (.tail _ hj)) (v9 i T) (s.map (v9 i)) (by rwa [show (s.map (v9 i)).map (x4 l)=s.map (x4 (i::l)) by rw [map_map];rfl])
   intro k' hk run;have r2:=v4 run (x0 i) fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩
   rw [<-x3 i hi T,<-show (s.map (v9 i)).map m4=(s.map m4).map (v1 (x0 i)) by simp only [map_map,Function.comp_def,x3 i hi]] at r2;exact s' k' hk r2
 exact hp l hT.1 T s (by rw [be hT.2];exact h)
abbrev y3:=Nat×Nat×Nat×Nat×Nat×Nat
abbrev y4:=Nat×Nat×Nat×Nat×Nat×Nat×Nat×Nat×B
def mkKwM (_ :y3):y4:=(0,0,0,0,0,0,0,0,false)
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
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L LN)
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,n0,n1,nl,cs,ps,nx):=c
 bif Nat.blt i n0 then (match aa8 cs i with | some ct=>k7b_2 k r a b z u v ct | none=>false)
 else bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa8 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):LN->Option LN
 | c0::c1::c2::c3::rest=>
  if Nat.blt c0 c.2.2.1&&ab0 c pq a b z u v c0 then some (c0::c1::c2::c3::rest)
  else if Nat.blt c1 c.2.2.1&&ab0 c pq a b z u v c1 then some (c1::c0::c2::c3::rest)
  else if Nat.blt c2 c.2.2.1&&ab0 c pq a b z u v c2 then some (c2::c0::c1::c3::rest)
  else if Nat.blt c3 c.2.2.1&&ab0 c pq a b z u v c3 then some (c3::c0::c1::c2::rest)
  else match rest with | h::tl=>if ab0 c pq a b z u v h then some (if Nat.blt h c.2.2.1 then h::c0::c1::c2::tl else c0::c1::c2::c3::tl) else none | []=>none
 | _=>none
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else ab2s c (p++q) a b z u v hs
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (p q hs:LN):Option LN:=
 let m:=Nat.lor kR kz
 ab2 c rl p q a b z false false m (ab2 c rl p q a b z false true (Nat.lor m kb) (ab2 c rl p q a b z true false (Nat.lor m ka) (ab2 c rl p q a b z true true (Nat.lor m (Nat.lor ka kb)) (some hs))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (p q:LN):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some hs else ab3 c rl a b z ka kb kR kz p q hs
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q hs:LN):Option LN:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) p q (some hs)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) p q h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) p q h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) p q h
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
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L LN)) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC16 nx)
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
theorem ab2x {c rl p q a b z u v m o r} (h:ab2 c rl p q a b z u v m o=some r):∃ hs,o=some hs/\ab2 c rl p q a b z u v m (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz p q o r} (h:k7b_1 c rl s a b z ka kb kR kz p q o=some r):∃ hs,o=some hs/\k7b_1 c rl s a b z ka kb kR kz p q (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0 q1 at h;dsimp only at h
 cases e1:Nat.blt hi t.cuts.length
 · rw [e1,bcf] at h;cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
   · rw [e2,bcf] at h
     cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1] at h;cases h
     | some l=>cases hn1:aa8 (toC16 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
       | none=>rw [hp1,hn1] at h;cases h
       | some sn=>
        rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
        have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
        have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
        rw [<-p2];apply x7 l sy
        have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
         have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
         exact hg _ (p2 ..▸nk)
        exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp (ha x hx);exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa9 hn1))
   · rw [e2,bct] at h;cases h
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
 have cbr:∀ {m hs' hs'' ex},ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl p q a b z u v m (some hs')=some hs''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m hs' hs'' ex hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    exact ab2s_ok ht hn nk br
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {hs1 hs2},uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) p q (some hs1)=some hs2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz hs1 hs2 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp hs';exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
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
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=an.mpr ⟨x,hx,Nat.beq_refl x⟩;rw [pr.2] at this;cases this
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
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC16 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 at h;rw [bta] at h
 have lp:∀ (Ws:L LN) hs,k7b_0 (q1 t k nt) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0 at hl;cases h1:ab8 (q1 t k nt) T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ad9s:Nat->Nat->LN->LN | 0,w,r=>w::r | k+1,w,r=>Nat.mod w 16::ad9s k (Nat.div w 16) r
def ad9:LN->LN | []=>[] | w::ws=>ad9s 15 w (ad9 ws)
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def ae1n:Nat->Nat->LN->Option (Nat×LN) | 0,a,r=>some (a,r) | k+1,a,x::r=>ae1n k (Nat.add x (Nat.mul 16 a)) r | _,_,[]=>none
def ae1 (pl:L LN) (pv:Nat):Nat->LN->LN->LN
 | 0,_,a=>a.reverse | _+1,[],a=>a.reverse
 | n+1,b::bs,a=>
  if Nat.blt b 11 then let h:=ad8 pl b;ae1 pl h n bs (h::a)
  else if Nat.blt b 14 then match bs with | x::r=>let h:=ad8 pl (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x));ae1 pl h n r (h::a) | []=>a.reverse
  else if Nat.beq b 14 then match bs with | r::rs=>if Nat.beq r 15 then match rs with | r0::r1::r2=>ae1 pl pv n r2 (ae0 pv (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) a) | _=>a.reverse else ae1 pl pv n rs (ae0 pv (Nat.add r 2) a) | []=>a.reverse
  else match bs with
  | c::rs=>
   if Nat.blt c 13 then match rs with | b2::r2=>let h:=ad8 pl (Nat.add 59 (Nat.add (Nat.mul 16 c) b2));ae1 pl h n r2 (h::a) | []=>a.reverse
   else match ae1n (if Nat.beq c 13 then 3 else if Nat.beq c 14 then 4 else 6) 0 rs with | some (h,r2)=>ae1 pl h n r2 (h::a) | none=>a.reverse
  | []=>a.reverse
def decHints (pl:L LN) (tk:Nat) (ws:LN):LN:=ae1 pl 0 tk (ad9 ws) []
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
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+72,ws)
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
end Packed
open Packed
def g_bank:List (List Nat):=toC16 [0x8888888888888888,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xa0a0a0a0a0a0a0a0,0xaaaa0000aaaa0000,0xff000000ff0000,0xcc00cc00cc00cc00,0x3300330033003300,0x2222222222222222,0xffffff00ffffff00,0x8080808080808080,0x7070707070707070,0xffffffffaaaa0000,0xcccc0000cccc0000,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0f0f00000,0xf0f00000f0f00000,0x3333000033330000,0x3333cccc3333cccc,0xcccccccc,0xffff0000,0xcccc0000cccc,0x5555000055550000,0xffffccccffffcccc,0xff000000ff000000,0x4444444444444444,0xcc00cc00cc00cc,0x33ff330033ff3300,0xaaaaaaaa,0xffffffffaaaaaaaa,0xb0b0b0b0b0b0b0b0,0x7700770077007700,0x5050505050505050,0xf0f0f0f000000000,0x8a8a8a8a8a8a8a8a,0xff000000ff00,0xffccffccffccffcc,0x2a2a2a2a2a2a2a2a,0xaaaaaaaaaaaa0000,0xffffffffffff0000,0xff33ff00ff33ff00,0xf000f000f000f000,0xd0d0d0d0d0d0d0d0,0x7777000077770000,0xf0f0f0f030303030,0x3f003f003f003f00,0x5555555500000000,0xcccccc00cccccc00,0x7f007f007f007f00,0xaa00aa00aa00aa00,0xf0f00000f0f0,0x8c8c8c8c8c8c8c8c,0x5555ffff00000000,0xff00ffccff00ffcc,0xcc00ff00cc00ff00,0xcc00cccccc00cccc,0xffffffffcccccccc,0x88888888cccccccc,0x6666666666666666,0xcccccccc88888888,0xaaaa8888aaaa8888,0x5f5f00005f5f0000,0xff00ff00,0xeeeeeeeeeeeeeeee,0x4c4c4c4c4c4c4c4c,0xff003300ff003300,0x4444cccc4444cccc,0x3f3f00003f3f0000,0xaaaa0000aaaa,0x30f030f030f030f0,0xf000f000f000f0,0xf0f0000ffff0000,0xff88ff88ff88ff88,0xc0ccccc0c0ccccc,0xc0c0c0ccccccccc,0x33cc33cc33cc33cc,0xf0f0f0f0,0x8888cccc8888cccc,0xcccccccccc00cc00,0xf0f0f0f0c0c0c0c0,0xa0a0a0a0a0a00000,0xaaaaaaaa00000000,0xa0a00000a0a00000,0xffff8888ffff8888,0x8888000088880000,0xcc003300cc003300,0xcc0ccc0ccc0ccc0c,0xcc44cc44cc44cc44,0x22aa22aa22aa22aa,0xcccccccc00000000,0x88aa88aa88aa88aa,0x7777770077777700,0xf0f03030f0f03030,0xaa00aa00aa00aa,0x33ff000033ff0000,0xaaff0000aaff0000,0x2020202020202020,0xcf00cf00cf00cf00,0x3030f0f03030f0f0,0xff80ff80ff80ff80,0xcccccccccccc0000,0xc0c00000c0c00000,0xc0f0c0f0c0f0c0f0,0xffffffffff00ff00,0x5050f0f05050f0f0,0x3333330033333300,0x5500550055005500,0xffc0ffc0ffc0ffc0,0x7777777777770000,0xc0c0c0c0c0c00000,0xc0c0c0c0c0c0c0c,0xf0f0f0f0a0a00000,0xfcfcfcfcfcfcfcfc,0xccffccccccffcccc,0xffffc0c0ffffc0c0,0x88ff888888ff8888,0xc0c0c0c080808080,0xffff0000aaaa0000,0x88cc88cc88cc88cc,0xeeeecccceeeecccc,0xfcfcccccfcfccccc,0xccff0000ccff0000,0xafaf0000afaf0000,0x3030303030300000,0x3333333300000000,0xa0a0f0f0a0a0f0f0,0xffaaff00ffaaff00,0xaaaa2222aaaa2222,0xf0f0c0c0f0f0c0c0,0x2222aaaa2222aaaa,0xffa0ffa0ffa0ffa0,0xccfcccfcccfcccfc,0x8800880088008800,0x4c4ccccc4c4ccccc,0xc0c0c0c0,0xdddd0000dddd0000,0xcfcf0000cfcf0000,0x7744774477447744,0x7777777777007700,0xeeee0000eeee0000,0x7777777722222222,0xffffa0a0ffffa0a0,0x8888aaaa8888aaaa,0xcc88cc88cc88cc88,0xcccc8888cccc8888,0x4c4c4c4c4c4ccccc,0xbbbb0000bbbb0000,0x88888888aaaaaaaa,0xc0c0f0f0c0c0f0f0,0xa8a88888a8a88888,0xf3f3f0f033330000,0x33333333cccccccc,0xf030f030f030f030,0xdd00dd00dd00dd00,0xcccccccc0000cccc,0xffff000000000000,0x5f005f005f005f00,0x55ff000055ff0000,0xffffffffa0a00000,0xfff0ff00fff0ff00,0xf0f0f000f0f0f000,0x8080cccc8080cccc,0xfff00000fff0000,0xaaaa0a0aaaaa0a0a,0xaaaa00aaaaaa00aa,0xf0f00000f0f0000,0x3f3f3f003f3f3f00,0xffffaaaaffffaaaa,0xaaaaaa00aaaaaa00,0x5f005f005f00ff00,0x2222888822228888,0x3333333333003300,0xaaaaaaaa22222222,0xdddd8888dddd8888,0x5f00ff005f00ff00,0xf000f000f000f00,0xa0f0a0f0a0f0a0f0,0x7f7f00007f7f0000,0x3333333322222222,0xbbbbbbbbaaaaaaaa,0xff0000ffff0000,0xecececececececec,0xfff0fff0fff0fff0,0xffaaffaaffaaffaa,0xb0b03030b0b03030,0xaaaa0000ffff0000,0x33330000ffff0000,0xa0aaaaa0a0aaaaa,0xaaaaaaaa0000aaaa,0xf0f0f0f00000f0f0,0xcceecceecceeccee,0xeaeaeaeaeaeaeaea,0xaa22aa22aa22aa22,0x5555555555550000,0xcccc0c0ccccc0c0c,0xececececececcccc,0x8888222288882222,0xff33ffccff33ffcc,0x3030303020202020,0xffff000000ff0000,0xffa0ff00ffa0ff00,0xffff3030ffff3030,0xaa88aa88aa88aa88,0x8080c0c08080c0c0,0x4040404040404040,0xa8a8a8a8a8a8a8a8,0xc000c000c000c000,0xc0ffc0c0c0ffc0c0,0xfcfcfcfcfcfccccc,0x8888888888880000,0xf000f00ff00ff00,0xf0f0f0f0f000f000,0x30b030b030b030b0,0xececccccececcccc,0xc0c08080c0c08080,0xff00ff0000000000,0xffff000033330000,0xdcdcdcdcdcdcdcdc,0xe0e0e0e0e0e0e0e0,0xa0ff0000a0ff0000,0x3030c0c03030c0c0,0xaaaa0000eeeecccc,0xffff8080ffff8080,0xf3f3000033330000,0x88008800880088,0x888800008888,0xff550000ff550000,0xf0f0a0a0f0f0a0a0,0xf0f0f000f0f0f0,0xcfcfcf00cfcfcf00,0x22aa220022aa2200,0xffffffff88880000,0xeeaacc00eeaacc00,0xff00ff88ff00ff88,0xdddddddddddd0000,0x22aa222222aa2222,0x7070303070703030,0xcf00cf00cf00ff00,0xc0c0000cccc0000,0xffff0000ff000000,0xf000f0f0f000f0f0,0x5500ff005500ff00,0xcc80cc80cc80cc80,0x303030303030f0f0,0x3030303070707070,0xc0c00000c0c0,0xcccc00cccccc00cc,0xcccc4444cccc4444,0xc000c000c000c0,0x44cc44cc44cc44cc,0xcccccc00cccccc,0xfffff0f0fffff0f0,0xfcfcfcfcececcccc,0xc0c03030c0c03030,0xbbbb8888bbbb8888,0x88888888ffff8888,0xdd55cc00dd55cc00,0xffff5f00ffff5f00,0xc0c0c0c4c4c4c4c,0x3f003f007f007f00,0x88aa888888aa8888,0x55550000ffff0000,0xfcf0fcf0cc00cc00,0xf3f0f3f033003300,0xffffffff33330000,0xff00fff0ff00fff0,0xff00ff00ffffff00,0xff330000ff330000,0xf0f0f0f000f000f0,0xaaaaaaaaaa00aa00,0x303030f0303030f0,0x3030303030f030f0,0x3030707030307070,0xf0f05050f0f05050,0xddddccccddddcccc,0xfcfcf0f0cccc0000,0xcccccccccccc,0xffffffff88888888,0xff30ff30ff30ff30,0xaa00aaaaaa00aaaa,0xfff0fff0ff00ff00,0xa0a0a0a0a0a0a0a,0xd8d8d8d8d8d8d8d8,0xaaaaaa00aaaaaa,0x30f0300030f03000,0xc000f00cc00ff00,0xb3b38080b3b38080,0xff007700ff007700,0xff77ff00ff77ff00,0x7f0033007f003300,0xc0c0c0c0c0ccccc,0x88008800cc00cc00,0x6a6a6a6a6a6a6a6a,0xeeeeaaaaeeeeaaaa,0xffffffffcccc0000,0xff00ff00ff0000,0x5050000050500000,0xaaaa8080aaaa8080,0xffaa0000ffaa0000,0xf050f050f050f050,0x80c080c080c080c0,0xc0c0c0c0c000c000,0xff22ff22ff22ff22,0x2222000022220000,0xcc000000cc0000,0xffccff00ffccff00,0xcccccccc00cc00cc,0xffffffff30303030,0xf8f8f8f8f8f8f8f8,0xffff5500ffff5500,0xc0c0c0c4c4ccccc,0xf000f005f00ff00,0xf3f3fcfc3333cccc,0x7f7f7f007f7f7f00,0xff888888ff888888,0x88ff000088ff0000,0xfff0fff0ffa0ffa0,0xff008800ff0088,0x7070707070700000,0xcc88cc00cc88cc00,0xf000f000f00ff00,0xdd55dd55cc00cc00,0xc0ff0000c0ff0000,0x30ff000030ff0000,0xffffff0033333300,0x4444000044440000,0xc000c00cc00cc00,0x2f2f00002f2f0000,0xdddddd00dddddd00,0xd5d50000d5d50000,0xf0c0f0c0f0c0f0c0,0xff00ffaaff00ffaa,0x33ff33ff33ff0000,0x222222aa222222aa,0xcc4ccc4ccc4ccc4c,0xa0a08080a0a08080,0x3070307030703070,0x7700330077003300,0x7755330077553300,0xaaaaaaaa00aa00aa,0xcfcfcfcfcfcf0000,0x3333333333330000,0xc080c080c080c080,0x88cc000088cc0000,0xbabababababababa,0xddddddddcccccccc,0xf0f0f0f030300000,0xccc0ccc0ccc0ccc,0xaaaaaaaa88888888,0xffffffffc0c0c0c0,0xddccddccddccddcc,0x50f050f050f050f0,0xaa000000aa000000,0xcc000000cc000000,0x3300ff003300ff00,0xaaa0aaa0aaa0aaa,0xf00ff000f00ff00,0xf0f000f0f0f000f0,0xf0f0fff0f0f0fff0,0xf0f0f000f0f0f00,0x8080f0f08080f0f0,0xb3a0b3a0b3a03300,0x7777ffff00000000,0x3030c0c3333cccc,0xffffffff3333cccc,0x7f4c7f4c7f4c7f4c,0x5f5f5f5f5f5f0000,0x7777888877778888,0x7777cccc7777cccc,0xf8f88888f8f88888,0xffc0ffc0ff80ff80,0xaa00aacceeccee,0x7300730073007300,0x3322330033223300,0x7700770033003300,0x88a888a888a888a8,0x33cc330033cc3300,0xcccc000000000000,0xcccc0000,0x3333ffff00000000,0xf0f0f0f0a0a08080,0xd0d00000d0d00000,0x8f8f00008f8f0000,0xd050d050d050d050,0xdfdfccccdfdfcccc,0xd5d5c0c0d5d5c0c0,0x3f3f3f3f2a2a2a2a,0x3f3f3f3f3f3f0000,0x22a222a222a222a2,0xcc0ccccccc0ccccc,0x2222222222220000,0xcccc8080cccc8080,0x20a020a020a020a0,0xa0a02020a0a02020,0xa2a22222a2a22222,0x7030703070307030,0x5f5fffff00000000,0x7575000075750000,0xa0a0a0a020202020,0xf000f003f003f00,0xf000f00cf00cf00,0x30f0303030f03030,0x4400cccc4400cccc,0xcc44cccccc44cccc,0x7050705070507050,0x3300330077007700,0x5555444455554444,0xcccc0000ffff0000,0x222222222222aaaa,0xf300f30033003300,0x330033003300ff00,0xffffffffa0a0a0a0,0xf0000000f00000,0xaa000000aa0000,0xfcfcfcfccccccccc,0xa000a000a000a000,0xbbbbaaaabbbbaaaa,0xf0000000f0000000,0xccffcc00ccffcc,0xccccfcfcccccfcfc,0x30f030033ff3300,0xb0b0f0f0b0b0f0f0,0xf3f30c0c3333cccc,0xc00ff00cc00ff00,0x80ff808080ff8080,0xf0f08080f0f08080,0x5555ff005555ff00,0x2288228822882288,0x7373730073737300,0x3333330077777700,0x888888aa888888aa,0x7777770033333300,0xf0f0f00ffffff00,0xf3f3f30033333300,0xf030f00ff33ff00,0x3f003f003f00ff00,0x2020f0f02020f0f0,0xff70ff70ff70ff70,0xf0f0f0f080808080,0x20aa20aa20aa20aa,0x7070000070700000,0x8888880088888800,0xeaeac0c0eaeac0c0,0xf0f00000a0a00000,0xf0f00005f5f0000,0xfcfcfcfcecececec,0x3f3f3f3f3f003f00,0xf030f0f0f030f0f0,0xccffccffccff0000,0x2222222222aa22aa,0xffd0ffd0ffd0ffd0,0xffff2222ffff2222,0x80aa80aa80aa80aa,0x22ff222222ff2222,0x8888888888008800,0x80cc80cc80cc80cc,0x30ba30ba30ba30ba,0x80a080a080a080a0,0x30ff303030ff3030,0xa0a0a0a8a8a8a8a,0x7373000073730000,0xc040c040c040c040,0x7733000077330000,0xe0e0c0c0e0e0c0c0,0xff22ff00ff22ff00,0xdd00ff00dd00ff00,0x7f003f007f003f00,0xcfcfcfcf8a8a8a8a,0x3333000077770000,0xffffccccffff8888,0x88880000cccc0000,0x7777000033330000,0xff00ffc0ff00ffc0,0xff003f00ff003f00,0x3f3fc0c03f3fc0c0,0xc0c0c000c0c0c000,0xa0a0a0a0a0aaaaa,0xaaeeaaeeaaeeaaee,0xccc0ccc0cc00cc00,0xf0f0000cfcf0000,0xf0f00003f3f0000,0xc0c0cccc0000cccc,0xcc00cccc0000cccc,0xffff0000cccc0000,0xff00ff00ffccffcc,0xff0f0000ff0f0000,0xa000a000a000a0,0x44444444cccccccc,0xcc00cc00cccccccc,0x3030000030300000,0xfafafafafafafafa,0xbb00bb00bb00bb00,0xaaee00ccaaee00cc,0x8888f8f88888f8f8,0x77ff770077ff7700,0x3c3c3c3c3c3ccccc,0x5f5f4c4c5f5f4c4c,0x7070700070707000,0x7070707070007000,0x7777777722220000,0x7070707020202020,0xc0ccccc4c4ccccc,0x7770770077707700,0x8080808080800000,0xd0d0d0d0d0d0f0f0,0xd0d0d0d0d0d00000,0xefaacf00efaacf00,0xdf55cf00df55cf00,0xeca0eca0eca0cc00,0xbfbf8080bfbf8080,0x33ff3300,0xffffffffcc000000,0x33ffffff00000000,0xdd007700dd007700,0xcf003f00cf003f00,0xbbbbeeeebbbbeeee,0x1111444411114444,0x3333cccc00000000,0x3333cccc,0xcccc333300000000,0x8c8ccccc8c8ccccc,0xc0c0000cccc,0x707070707070f0f0,0x2a2a2a2a2a2aaaaa,0xffa0ffa0ffa0ff00,0x77000000770000,0x2222f2f22222f2f2,0x2222ff222222ff22,0x8888ff888888ff88,0x88888888ff88ff88,0xd5d58080d5d58080,0xb8b8b8b8b8b8b8b8,0x80f080f080f080f0,0x6060606060606060,0x5050707050507070,0x70007000700070,0x8f008f008f008f00,0xaaaa2020aaaa2020,0xaaaaaaaa20202020,0xdd550000dd550000,0xff00cc00ff00cc,0x7733770077337700,0x7070f0f07070f0f0,0x6666000066660000,0xdfdf8888dfdf8888,0xa0eca0eca0eca0ec,0x88f888f888f888f8,0xfcf0cc00fcf0cc00,0x80b080b080b080b0,0xaa22aa00aa22aa00,0xeeeeeeaaeeeeeeaa,0xc0c0c0ccc0ccc0c,0x22ee22ee22ee22ee,0xf0f0f0f020202020,0xd000d000d000d0,0xdddddddddd00dd00,0xcf8acf8acf8acf8a,0xbaba3030baba3030,0x8a8a00008a8a0000,0xbbaa3300bbaa3300,0x7575303075753030,0xcfcfcfcfcf00cf00,0xa0a0a0a2a2a2a2a,0xf0303030f0303030,0x30303030f0f03030,0xff8cff8cff8cff8c,0x8c8c00008c8c0000,0x3f2a3f2a3f2a3f2a,0xd5c0d5c0d5c0d5c0,0x5500ddcc5500ddcc,0xcceecccccceecccc,0xcccccccc88880000,0x4040c0c04040c0c0,0x88cc888888cc8888,0x3f3f2a2a3f3f2a2a,0x3300770033007700,0xffccffccff88ff88,0xcccc000088880000,0x7f407f407f407f40,0xc000c0c0c000c0c0,0xc0c0c0c00000c0c0,0xff0000ccffcccc,0xffffffff00cc00cc,0xff33ff3300000000,0xf0fcf0fc00cc00cc,0x303000033330000,0xf0f0fcfc0000cccc,0xffffffffcccccc00,0xfffff0f0ffffc0c0,0xa0a0a0a080808080,0xf0f00000c0c00000,0xfff0fff0ff30ff30,0xf0f0000030300000,0xfffff0f0ffff3030,0xcc0000cccc0000,0x88888888,0xffcc0000ffcc0000,0xa0a00000a0a0,0xccccccccffffcccc,0xf0a0f0a0f0a0f0a0,0x3322332233223322,0xffffffff00aa00aa,0x3333222233332222,0xfffff0f0ffff0000,0xcccc0000cccccccc,0xccccffff00000000,0xffff00000000,0xff00ff00000000,0xf500f500f500f500,0xa2a2a2a2a2a2a2a2,0x3c3c3c3c3c3c3c3c,0xc8c8c8c8c8c8c8c8,0xf5f0f5f0f5f0f5f0,0xff000f00ff000f00,0x7c7c7c7c7c7c7c7c,0x808080808080808,0xaaa0aaa0aaa0aaa0,0xccc0ccc0ccc0ccc0,0x8888a8a88888a8a8,0x8f888f888f88ff88,0x77ff770033ff3300,0x777788883333cccc,0x7777cccc3333cccc,0xf5f5f5f5a0a00000,0xdd117744dd117744,0xf3f3cccc3333cccc,0xc3c3cccc3333cccc,0x7f337f007f337f00,0xffff7f00ffff7f00,0xdd558800dd558800,0xccff8888ccff8888,0x6666660066666600,0xeca0cc00eca0cc00,0xdf5fcc00df5fcc00,0x8f8f8888dfdf8888,0xccfcccfcccecccec,0xcc0ccc0ccc4ccc4c,0x8f888f88df88df88,0xffff0f00ffff5f00,0xf0ff0000a0ff0000,0xfcfcccccececcccc,0xfff0ff00ffa0ff00,0xf00ff005f00ff00,0x7777707077772020,0x1155110011551100,0xaaee0000aaee0000,0xacacccccacaccccc,0x2020202020200000,0x88aa88aa88aa00aa,0xecececececec0000,0xb3b3b3b3b3b30000,0xdd55dd55dd550000,0x7755775577550000,0x223388cc223388cc,0x7733ddcc7733ddcc,0xcf00cf00df00df00,0xffff3030ffff2020,0xc0ffc0ffc0ff0000,0x33cc33cc,0xf3fcf3fc33cc33cc,0x30c030c33cc33cc,0x22aa88aa22aa88aa,0xf3f3f3f033333300,0x8a8a8a8a8a8aaaaa,0xcfcccfcccfccffcc,0xff880000ff880000,0x6e6e6e6e6e6e6e6e,0x7f7f7f7f7f007f00,0x7f7f7f7f7f7f0000,0xdfdf0000dfdf0000,0xf080f080f080f080,0x2020707020207070,0x7000700070007000,0xffff7070ffff7070,0x707000007070,0x70f070f070f070f0,0x7788778877887788,0x50d050d050d050d0,0x55dd000055dd0000,0xff770000ff770000,0xd0d05050d0d05050,0x5050d0d05050d0d0,0xffffffff22220000,0x9090909090909090,0x6600660066006600,0x66006600660066,0x666600006666,0x9999000099990000,0xe0e00000e0e00000,0x1f1f00001f1f0000,0x1010f0f01010f0f0,0xeeee0e0eeeee0e0e,0xeeeeee00eeeeee00,0xeeee00eeeeee00ee,0xeca0eca0eca0eca0,0xececa0a0ececa0a0,0xa0a0ececa0a0ecec,0xa0a0a0a0ecececec,0x5f5f5f005f5f5f00,0xa0a0ffa0a0a0ffa0,0xdc50dc50dc50dc50,0x50dc50dc50dc50dc,0xdcdc5050dcdc5050,0xafaf8c8cafaf8c8c,0x5050dcdc5050dcdc,0xafafaf00afafaf00,0x5050ff505050ff50,0xf0f0f0f0a0a0000,0x55dd00cc55dd00cc,0x33ff33ff22aa22aa,0xff33ff33aa22aa22,0x3333ffff2222aaaa,0xffffccccaaaa8888,0xffff3333aaaa2222,0xffff0f0faaaa0a0a,0xf000f000a000a000,0xf000f000a000a0,0xf000f005f005f00,0xfffff0f0ffffa0a0,0xf0f00000a0a0,0xffffff00aaaaaa00,0xffff00ffaaaa00aa,0xf0f05050f0f0,0xf3f03300f3f03300,0xb0b08080b0b08080,0x5511550055115500,0xeeaeeeaeeeaeeeae,0x2222220022222200,0x808080f0808080f0,0x505050f0505050f0,0x5050f0505050f050,0x8080808080f080f0,0x808080808080f0f0,0xf020f020f020f020,0x20f020f020f020f0,0xf0f02020f0f02020,0xd000d000d000d000,0x2f002f002f002f00,0xffffd0d0ffffd0d0,0xd0d00000d0d0,0xaaaaaaaa80808080,0xffddff00ffddff00,0x202020f0202020f0,0x2020202020f020f0,0x202020202020f0f0,0xffb0ffb0ffb0ffb0,0xbbbbbb00bbbbbb00,0x6c6c6c6c6c6c6c6c,0xb3b30000b3b30000,0xccecccecccecccec,0xff55ff55cc44cc44,0x5555ffff4444cccc,0xbaba0000baba0000,0xff303030ff303030,0xa0ffa0a0a0ffa0a0,0xa000a0a0a000a0a0,0xa0a0a0a0a000a000,0x5f5f5f5f5f005f00,0x4444cc444444cc44,0x8c008c008c008c00,0x8c008c008c008c,0xffff8c8cffff8c8c,0x8c8c00008c8c,0x7350735073507350,0xb030b030b030b030,0xa000f0f0a000f0f0,0xffff88ccffff88cc,0x88cc000088cc,0x4c0c4c0c4c0c4c0c,0x4c0ccccc4c0ccccc,0xb0f03030b0f03030,0xeeffcccceeffcccc,0x2233000022330000,0xddcc5500ddcc5500,0xaaff88ccaaff88cc,0x7733550077335500,0x6666cccc6666cccc,0x7755775533003300,0x5544ffcc5544ffcc,0xccff88aaccff88aa,0x33ff22aa33ff22aa,0xc0c4c4c0c0c4c4c,0x3030b0b03030b0b0,0xff80ffc0ff80ffc0,0x8800cc008800cc00,0xff88ffccff88ffcc,0x8800cc008800cc,0x4c4c0c0c4c4c0c0c,0x20a030f020a030f0,0x80a0c0f080a0c0f0,0xaa88ffccaa88ffcc,0xffffc0c0ffff8080,0x30f030f020a020a0,0xc0f0c0f080a080a0,0xf0f0c0c0a0a08080,0xf0f03030a0a02020,0xcc00cc0088008800,0xcc00cc00880088,0xcccc00008888,0xc0c0cccc8080cccc,0xff88ff88ffccffcc,0x88008800cc00cc,0xffff8888ffffcccc,0x88880000cccc,0xcc44cc44cc00cc00,0x4444cccc0000cccc,0x55dd55dd00cc00cc,0xdddd5555cccc0000,0x5555dddd0000cccc,0xeaea0000eaea0000,0xffc0c0c0ffc0c0c0,0xbfbf0000bfbf0000,0x2aaa2aaa2aaa2aaa,0x3fff00003fff0000,0xffc00000ffc00000,0x5555404055554040,0xffff00003f3f0000,0x3fc03fc03fc03fc0,0xff3f0000ff3f0000,0x3f3fcccc3f3fcccc,0x3030f0303030f030,0x30303030f030f030,0xc000f0f0c000f0f0,0x30f030f030f00000,0xf0cffcc0f0cffcc,0xf0c0f0cffccffcc,0xffccffccffcc,0xffccffcc0000ffcc,0x33333300ffffff00,0xff0fff00ffffff00,0xc0f0c0f0c0f00000,0xf000000ff0000,0xf0f0f0f0c0c00000,0x3300cc003300cc00,0xf0f0c0cffffcccc,0x5f007f005f007f00,0x3f330f00ff33ff00,0xffffff00cccccc00,0xf000f000c000c000,0xfff0fff0ffc0ffc0,0xf000f000c000c0,0xf0f00000c0c0,0xf000f00030003000,0xf000f000300030,0xf0f000003030,0xcccccc00ffffff00,0xc444c444c444c444,0xc8c88888c8c88888,0x3c3ccccc3c3ccccc,0xcf00ff00cf00ff00,0xccccccccc0c00000,0xff0cff0cffccffcc,0xc000c00cc00cc,0xffff0c0cffffcccc,0xfff3ff00ff33ff00,0x3330333033003300,0xcfcfccccffffcccc,0xf0fff0f000ff0000,0x4444440044444400,0xcccccc0000000000,0xcccccc00,0x333333ff00000000,0xccffccccffffcccc,0x33000033330000,0xc4c4c4c4c4c44444,0xa8a8a8a8a8a88888,0xa0aaa0aaa0aa00aa,0x8080000080800000,0xeecceecceecceecc,0xcccceeeecccceeee,0xbb88bb88bb88bb88,0x7777444477774444,0xff00ff00cc00cc,0x8800888888008888,0xeeee2222eeee2222,0xffffffff22222222,0x22f222f222f222f2,0xf2f22222f2f22222,0x22222222ff22ff22,0x22222222ffff2222,0xb0b00000b0b00000,0x4f4f00004f4f0000,0xff44ff44ff44ff44,0xa0a0a0a0,0xffccccccffcccccc,0x40c040c040c040c0,0xeac0eac0eac0eac0,0xba30ba30ba30ba30,0xcc880000cc880000,0x3377000033770000,0xcc440000cc440000,0x33bb000033bb0000,0xc0eac0eac0eac0ea,0xa0f00000a0f00000,0x5000f0f05000f0f0,0x7530753075307530,0x3333333322220000,0x2a2a00002a2a0000,0xaaffaaaaaaffaaaa,0xcfcf8a8acfcf8a8a,0xff00aa00ff00aa,0xc0c04040c0c04040,0xc0c0eaeac0c0eaea,0x3030baba3030baba,0xff55ff00ff55ff00,0xff55ff55ff00ff00,0xaa80aa80aa80aa80,0xaa2aaa2aaa2aaa2a,0x2a2aaaaa2a2aaaaa,0x8080aaaa8080aaaa,0xc0c0ffc0c0c0ffc0,0xc0c000c0c0c000c0,0xc0c0c0c0ffc0ffc0,0xc0c0c0c000c000c0,0xc0c0c0c0ffffc0c0,0xaa20aa20aa20aa20,0xff30ff00ff30ff00,0x2020aaaa2020aaaa,0x3030ff303030ff30,0x30303030ff30ff30,0x30303030ffff3030,0x30f0000030f00000,0xffccffccff00ff00,0xffffff00ff00ff00,0x7755000077550000,0xc0f00000c0f00000,0xff00ffffff00ff00,0xffff3333cccc0000,0xcccc0000cc000000,0xffffcccccccccccc,0xaa00aa88aa00aa88,0x33f3000033f30000,0xfafaaaaafafaaaaa,0xccc0cc00ccc0cc00,0xfffffffff0f00000,0xccccffccccccffcc,0xff00ffff00000000,0x3333000033ff0000,0x33ff000033330000,0x88888888aaaa8888,0xaa0aaa0aaa0aaa0a,0xffffececffffecec,0x4c4c00004c4c,0x5f0000005f00,0x5700570057005700,0xf2f2f2f2f2f2f2f2,0x3232323232323232,0x5454545454545454,0xf300f300f300f300,0x5fff00005fff0000,0x50f0f0f050f0f0f0,0x3f00ff003f00ff00,0x30f0f0f030f0f0f0,0xaf00af00af00af00,0xaa00ff00aa00ff00,0xfff0f0f0fff0f0f0,0xfaaaf000faaaf000,0xfffff000fffff000,0xf0000000f000,0xfa00fa00fa00fa00,0xfa00fa00fa00fa,0xfafa0000fafa,0xffff0a0affff0a0a,0xffff0c0cffff0c0c,0xfcf0fcf0fcf0fcf0,0xffffcc00ffffcc00,0x5550555055505550,0xfff00000fff0,0xffff0f00ffff0f00,0x5555550055555500,0x7c7c7c7c7c7ccccc,0xa8a8a8a8ececcccc,0x5f555f555f00ff00,0x88007700cc003300,0x88003300cc003300,0x6666888866668888,0x9999666699996666,0xfcf0f3f0cc003300,0xcccc33333333cccc,0xc000300cc003300,0xfc00f300cc003300,0xc003300cc003300,0xc00f300cc003300,0x3c003300cc003300,0x4c007f004c007f00,0x8f708f708f708f70,0xdf558f00df558f00,0x8f8f70708f8f7070,0x7700880077008800,0x8800770088007700,0xf0f06060f0f06060,0xf0f09090f0f09090,0x606666606066666,0x6600666666006666,0x9f9f88889f9f8888,0xdfdfdf88dfdfdf88,0x5757575757570000,0xdfdfdfdfdfdf8888,0x7770777077207720,0x2a2a2a2a2a2a0a0a,0x22aa22aa22aa00aa,0x2fd02fd02fd02fd0,0x2f2fd0d02f2fd0d0,0x8a8a8a8a8a8a0a0a,0x2f222f222f22ff22,0xa8a8a8a8a8a80000,0x2080208020802080,0x20a0200020a02000,0x2020808020208080,0x8080202080802020,0x738c738c738c738c,0x73738c8c73738c8c,0x238c238c238c238c,0x23af230023af2300,0x7373dcdc7373dcdc,0x23238c8c23238c8c,0x773388cc773388cc,0x7733cccc7733cccc,0x6633cccc6633cccc,0x778833cc778833cc,0x228833cc228833cc,0x33cc33cc22882288,0x3333cccc22228888,0xcccc333388882222,0x33cc33cc77887788,0x3333cccc77778888,0x3c3c3c3c6c6c6c6c,0x7788778833cc33cc,0x2288228833cc33cc,0x22aa220033ff3300,0x7777dddd3333cccc,0x222288883333cccc,0xf0f0f0f030303000,0xd070d070d070d070,0x2a8a2a8a2a8a2a8a,0xf0f0f0f0c030c030,0x2288220022882200,0x882288aa882288aa,0xeca0cc80eca0cc80,0x330f330033ff3300,0xd050d0f0d050d0f0,0xf0f0f0f0c000c0f0,0xf3fff3f033ff3300,0xd0d07070d0d07070,0xff22ff88ff22ff88,0xee00bb00ee00bb00,0x7070d0d07070d0d0,0x8a8a2a2a8a8a2a2a,0xff30ffc0ff30ffc0,0x2a2a8a8a2a2a8a8a,0x88aa22aa88aa22aa,0xeeaabbaaeeaabbaa,0xffffffffcc003300,0x33ffccff00000000,0xcc003300ff00ff00,0xf0f0f0f03030c0c0,0xf0f0f0f0c0c03030,0xff00ff00cc003300,0xf000f005f007f00,0xaa88aa88aa22aa22,0xaaaa8888aaaa2222,0xcccccc0033333300,0x33ff3333ccffcccc,0xff00ff03fc03fc0,0xf0ff0f03f3fc0c0,0xff00ff0cf30cf30,0xf0ff0f0cfcf3030,0xa8ff0000a8ff0000,0xf30cf30c33cc33cc,0xf3fff30033ff3300,0x666666aa666666aa,0x333333ffcccccc00,0xa0ffa0a0a0ff0000,0xc0ffc0c0c0ff0000,0x30ff303030ff0000,0xcc33cccc3333cccc,0x7f7f7f7f2a2a2a2a,0x80ff000080ff0000,0xff808080ff808080,0xaaaa8a8aaaaa8a8a,0x7040704070407040,0x8f8f8f008f8f8f00,0x8f8f8f8f8f008f00,0x8f8f8f8f8f8f0000,0x66ee66ee66ee66ee,0xd850d850d850d850,0x77ff77ff22aa22aa,0x77ff77ff77ff0000,0x3388338833883388,0xee66ee66ee66ee66,0x50d850d850d850d8,0x55dd008855dd0088,0xff77ff77aa22aa22,0x88ff88cc88ff88cc,0xf7f07700f7f07700,0x88ff88ff88ff0000,0x6666eeee6666eeee,0xd8d85050d8d85050,0x7777ffff2222aaaa,0xeeee8888eeee8888,0xafaf8888afaf8888,0xffff8888aaaa8888,0xeeee6666eeee6666,0x5050d8d85050d8d8,0xffff7777aaaa2222,0x2727000027270000,0x7777000022220000,0xfff0fff0ff80ff80,0xff66ff66ff66ff66,0x9900990099009900,0xffff6666ffff6666,0x7720772077207720,0x6464646464646464,0xdf88df88df88df88,0x7777202077772020,0xd8d80000d8d80000,0x7722770077227700,0xd8d8f8f8d8d8f8f8,0xd0d08080d0d08080,0xffddff88ffddff88,0x2200770022007700,0x80808080d0d0d0d0,0x88880000dddd0000,0xf8f8f8f8a8a8a8a8,0x7740774077407740,0xbfbf8888bfbf8888,0x7700774477007744,0x8fff88888fff8888,0x88f8888888f88888,0x7700777077007770,0x707070f0707070f0,0x80f0808080f08080,0x70f0707070f07070,0x7070707070f070f0,0x7700770077000000,0x880088008800ff00,0x88ff88ff88ff8888,0x7700770077777700,0x20e020e020e020e0,0xd010d010d010d010,0xe0e02020e0e02020,0x22e222e222e222e2,0xe2e22222e2e22222,0x22ee222222ee2222,0xdfdfdf00dfdfdf00,0xdfdfdfdfdf00df00,0xdfdfdfdfdfdf0000,0xd0d0d000d0d0d000,0x2f2f2f002f2f2f00,0xd0d0d0d0d000d000,0x2f2f2f2f2f002f00,0x2f2f2f2f2f2f0000,0xfdf0dd00fdf0dd00,0x22ff22ff22ff0000,0xdd80dd80dd80dd80,0x7f7f22227f7f2222,0xdd88dd00dd88dd00,0x22f2222222f22222,0xddd0dd00ddd0dd00,0x20f0202020f02020,0x220022002200ff00,0xffff4f00ffff4f00,0xb0ff0000b0ff0000,0xffb0ff00ffb0ff00,0x4f00ff004f00ff00,0x7f447f447f447f44,0xbbbb8080bbbb8080,0x7f207f207f207f20,0xdf80df80df80df80,0x7f7f20207f7f2020,0xdfdf8080dfdf8080,0x7f2a7f2a7f2a7f2a,0xdf8adf8adf8adf8a,0x7575202075752020,0x5fa05fa05fa05fa0,0xcf80cf80cf80cf80,0x222a222a222a222a,0x7f307f307f307f30,0x5f5fa0a05f5fa0a0,0xb3003300b3003300,0xb3a03300b3a03300,0xcfcf8080cfcf8080,0x2a2a22222a2a2222,0x7f7f30307f7f3030,0x8a8a88888a8a8888,0xff80ffccff80ffcc,0x7f5f33007f5f3300,0x808080cc808080cc,0x202020a0202020a0,0x8080cc808080cc80,0x4c4ccc4c4c4ccc4c,0x80cc808080cc8080,0x20a0202020a02020,0x8080808080cc80cc,0x2020202020a020a0,0x80808080cc80cc80,0x4c4c4c4ccc4ccc4c,0x808080808080cccc,0xececececececa0a0,0x202020202020a0a0,0x80808080cccc8080,0xdcdcdc00dcdcdc00,0xff00ff8cff00ff8c,0xff007300ff007300,0x8c8c8c008c8c8c00,0x8cff8c8c8cff8c8c,0xdcdcdc50dcdcdc50,0x7373735073737350,0x8caf8c8c8caf8c8c,0xdc50dcdcdc50dcdc,0xb030f0f0b030f0f0,0x8c0ccccc8c0ccccc,0x70f0303070f03030,0xc8c08800c8c08800,0xf050f050c040c040,0xf050f05030103010,0xf0faf0fac0eac0ea,0xf0faf0fa30ba30ba,0x80c0cccc80c0cccc,0xa0f080c0a0f080c0,0xa0f02030a0f02030,0xe0f0c0c0e0f0c0c0,0xecfcccccecfccccc,0xbaff3030baff3030,0xaaff2030aaff2030,0xa8fc88cca8fc88cc,0x5d0cddcc5d0cddcc,0x7777ffff22220000,0xddddffff88880000,0x55aaff0055aaff00,0x55ffffff00aa0000,0xff55ffffaa000000,0xbfaa3f00bfaa3f00,0xe0a0c000e0a0c000,0xb0a03000b0a03000,0xc0ff80aac0ff80aa,0x3f007f003f007f00,0x30ff20aa30ff20aa,0x30f020a030f020a0,0xc0f080a0c0f080a0,0xc0f080f0c0f080f0,0x80f0c0f080f0c0f0,0x88f8ccfc88f8ccfc,0xf8f8ccccf8f8cccc,0x88ffcccc88ffcccc,0x7f553f007f553f00,0xdfdf8a8adfdf8a8a,0xd050c000d050c000,0x7050300070503000,0x88a8ccfc88a8ccfc,0xdd5dcc0cdd5dcc0c,0xa8a8cccca8a8cccc,0x5d5dcccc5d5dcccc,0x88aacccc88aacccc,0xdd55ccccdd55cccc,0x7575757520202020,0xff00ffccff00ff88,0xff003300ff007700,0xcccccc0088888800,0xccffcccc88ff8888,0xcccccc00dddddd00,0xccfcccfc88a888a8,0x33f333f322a222a2,0xfcfccccca8a88888,0xf3f33333a2a22222,0xccc0ccc0cc80cc80,0x3330333033203320,0xcfcccfccdfccdfcc,0xc0ccc0cc80cc80cc,0xccccc0c0cccc8080,0x3333303033332020,0xcfcfccccdfdfcccc,0x333333ff222222aa,0xccccccff888888aa,0xccffcccc88aa8888,0x33ff333322aa2222,0xf0f03030b0b03030,0xdddddd00cccccc00,0xff00ff88ff00ffcc,0xff007700ff003300,0xff77ff00ff33ff00,0x8800ff00cc00ff00,0x88888800cccccc00,0x88ff8888ccffcccc,0xdddddd55cccccc00,0x7777775533333300,0x88aa8888ccffcccc,0xdd55ddddcc00cccc,0x2aea2aea2aea2aea,0xd5d5d500d5d5d500,0xd5d5d5d5d500d500,0xd5d5d5d5d5d50000,0x7340734073407340,0xbfbf8c8cbfbf8c8c,0x44444c4c44444c4c,0xffffff003f3f3f00,0xff0000c0ffc0c0,0x808080aa808080aa,0xffffffff3f3f3f00,0x7575750075757500,0x7575757575007500,0x7575757575750000,0x30ff30ff30ff0000,0x202020aa202020aa,0xbbeebbeebbeebbee,0x1144114411441144,0x8822882288228822,0x30c030c030c030c0,0xc030c030c030c030,0x33cc000033cc0000,0xcc330000cc330000,0x33cc33cc00000000,0xffffffff33cc33cc,0xcc33cc3300000000,0x30f000033ff0000,0x33ff330000000000,0xf3f0000033000000,0xc0f0000ccff0000,0x6666aaaa6666aaaa,0xbbbbccccbbbbcccc,0x33ccff0033ccff00,0x33ffcccc33ffcccc,0x3333ffffcccc0000,0x3333ccccffffcccc,0xffffcccc3333cccc,0x3000f003300ff00,0xa0f080f0a0f080f0,0xf000f0cff00ffcc,0xf00cfccff00ffcc,0xcc0000ffff0000,0xfcf0fff0cc00ff00,0xf000f00cf00ff00,0xf300f00033000000,0xfff3fff0ff33ff00,0xccc0fff0cc00ff00,0x33003300cc00cc00,0xff33ff33ffccffcc,0x33003300cc00cc,0xcc00cc0033003300,0x33330000cccc0000,0xffff3333ffffcccc,0x33330000cccc,0xcccc000033330000,0xf555f555c444c444,0xffa0ffa0ff80ff80,0x5f005f007f007f00,0xaaaaa0a0aaaa8080,0xff00fff0ff00ffc0,0xff000f00ff003f00,0xf0f0f000c0c0c000,0xf0f0f003f3f3f00,0xfff0ff00ff30ff00,0xf00ff00cf00ff00,0xaaaaa0a0aaaa2020,0xf0f0f00030303000,0xf0f0f00cfcfcf00,0xaaa0aaaceeeceee,0x8808cccc8808cccc,0x5a5aaaaa5a5aaaaa,0x5c5ccccc5c5ccccc,0x5700770057007700,0x5757000057570000,0xffffffffa8a88888,0xff0ff000ff0ff00,0xc0ccccccc0ccccc,0xfcfcfc00cccccc00,0xf3ff000033ff0000,0xcff0000ccff0000,0xaaaaa2a2aaaa2222,0xff00ff0cff00ffcc,0xff00f300ff003300,0xc0c0c00cccccc00,0xc0cff0cccccffcc,0xcff0c0cccffcccc,0x8a8a8888aaaa8888,0xff03ff00ff33ff00,0xfc00ff00cc00ff00,0xffc0ffccff00ffcc,0x3f003300ff003300,0xcc0ccc00cccccc00,0x3303330033333300,0xcccfccccccffcccc,0xccc0cccccc00cccc,0xfcfcfcf0cccccc00,0xc0c0f0cccccffcc,0xfcfcf0fccccc00cc,0xc0f0c0cccffcccc,0xfcf0fcfccc00cccc,0x8c8c8c0c8c8c8c0c,0xd0d0d050d0d0d050,0xb0b0b0f0b0b0b0f0,0x7070705070707050,0xb0b030b0b0b030b0,0xb030b0b0b030b0b0,0x8c0c8c8c8c0c8c8c,0x7050707070507070,0xd050d0d0d050d0d0,0x88aa8888aaaa8888,0xd0d0d0d0d050d050,0x7070707070507050,0xf0f0303030f03030,0xd0d0d0d0d0d05050,0xc0f0c0f0c0f000f0,0x7070707070705050,0xcecececececeeeee,0xa2a2a2a2a2a22222,0xff30ff30ff30ff00,0xc0ccc0ccc0cc00cc,0xffffffff80808080,0xffffffff70707070,0x70707070,0x77ff000077ff0000,0xf070f070f070f070,0xff88ff00ff88ff00,0xf0f07070f0f07070,0xff00ff00880088,0xffff000088880000,0xf0f0f0f070707070,0xff00ff00ff88ff88,0xffff000077770000,0xf888f888f888f888,0x8808880888088808,0x808888808088888,0x8888080888880808,0x8888008888880088,0x8888888800880088,0x8888888800008888,0xee22ee22ee22ee22,0x2222eeee2222eeee,0xee0eee0eee0eee0e,0xe0eeeee0e0eeeee,0xee00eeeeee00eeee,0xffffffffd0d0d0d0,0xd0d0d0d0,0xff220000ff220000,0xdd000000dd0000,0x22ff000022ff0000,0xd0d0f0f0d0d0f0f0,0xff002200ff0022,0xff00ff00220022,0xffff000022220000,0xf222f222f222f222,0xff222222ff222222,0xb000b000b000b000,0xb000b000b000b0,0x4f004f004f004f00,0xffffb0b0ffffb0b0,0xb0b00000b0b0,0x4040f0f04040f0f0,0xeeee4444eeee4444,0x44f444f444f444f4,0xf4f44444f4f44444,0x4444f4f44444f4f4,0x4444ff444444ff44,0x44ff444444ff4444,0xecec0000ecec0000,0x4c4c00004c4c0000,0x3320332033203320,0xdfccdfccdfccdfcc,0x3333202033332020,0xcccccccc80808080,0x3333333320202020,0xa080a080a080a080,0x5f4c5f4c5f4c5f4c,0xa020a020a020a020,0xb3a0b3a0b3a0b3a0,0x2020a0a02020a0a0,0xb3b3a0a0b3b3a0a0,0x8080a0a08080a0a0,0x5f5f5f5f4c4c4c4c,0xa0a0a000a0a0a000,0xa0a000a0a0a000a0,0xa0a0a0a0ffa0ffa0,0xa0a0a0a000a000a0,0xa0a0a0a0ffffa0a0,0xa0a0a0a00000a0a0,0xdcdc0000dcdc0000,0xcc40cc40cc40cc40,0x4040cccc4040cccc,0xfafa5050fafa5050,0xaf8caf8caf8caf8c,0x7373505073735050,0x50ff505050ff5050,0xe0c0e0c0e0c0e0c0,0xeecc0000eecc0000,0x44cc000044cc0000,0xbb330000bb330000,0x8c0c8c0c8c0c8c0c,0x50f0000050f00000,0xaf0f0000af0f0000,0x8800cccc8800cccc,0xeeccaa00eeccaa00,0x55ff44cc55ff44cc,0xaa00eeccaa00eecc,0xbb33aa00bb33aa00,0x55ff55ff44cc44cc,0xaa00aa00eecceecc,0xfaf0aa00faf0aa00,0xaa00faf0aa00faf0,0x55ff55ff55ff0000,0xaa00aa00ffffaa00,0xc0d0c0d0c0d0c0d0,0xccdd0000ccdd0000,0x3322ffaa3322ffaa,0xcc88ffaacc88ffaa,0xf0a00000f0a00000,0xf0affaa0f0affaa,0xc0e0c0e0c0e0c0e0,0xccee0000ccee0000,0xffffffffcc44cc44,0xcc44cc44,0xf0500000f0500000,0xccee00aaccee00aa,0x33bb00aa33bb00aa,0xf0fa00aaf0fa00aa,0xaa00aaffff00aa,0xd0c0d0c0d0c0d0c0,0xddcc0000ddcc0000,0x2030203020302030,0x5f0f00005f0f0000,0xf5f05500f5f05500,0x5500f5f05500f5f0,0x8c8c0c0c8c8c0c0c,0xffffffffaa000000,0xffffffff00aa0000,0xffff5555aaaa0000,0x22aa000022aa0000,0xaa880000aa880000,0xaa220000aa220000,0x88aa000088aa0000,0xaaaa000088880000,0xaaaa000022220000,0xaafa00f0aafa00f0,0xaa0a0000aa0a0000,0xaaaa0000aa000000,0x5555ffff5500ff00,0xaaaa0000ffaaff00,0xaaaa000000aa0000,0xcc008800cc008800,0xc0c0d0d0c0c0d0d0,0x3030202030302020,0xcc00cc44cc00cc44,0xc0c0e0e0c0c0e0e0,0xc0c8c8c0c0c8c8c,0xcc00cc88cc00cc88,0xcc00eeaacc00eeaa,0x3300bbaa3300bbaa,0xffff5555cccc4444,0xaaaacccceeee,0xaaaaff00ffaa,0xd0d0c0c0d0d0c0c0,0x2020303020203030,0xcc44cc00cc44cc00,0x55f500f055f500f0,0xeeee0000cccc0000,0xbbbb000033330000,0xcc88cc88cc00cc00,0x8888cccc0000cccc,0xffccffccaa88aa88,0xccffccff88aa88aa,0xccccffff8888aaaa,0xc0c0c0c0d0d0d0d0,0xcccc0000dddd0000,0xff0fff0faa0aaa0a,0xf0fffff0a0aaaaa,0xff00ffffaa00aaaa,0xcc00cc00cc44cc44,0xcccc4444cccc,0xdddd0000cccc0000,0xaa88aa88ffccffcc,0xaaaa8888ffffcccc,0x7777555533330000,0xaaaaaa00ffffff00,0x5555ff550000ff00,0x55ff555500ff0000,0xff2aff2aff2aff2a,0xd500d500d500d500,0xffff2a2affff2a2a,0xffffffff2a2a2a2a,0xaaaa2a2aaaaa2a2a,0xffffffff3f3f0000,0xffff0000c0c00000,0xaaaaaaaa2a2a2a2a,0xc0c0c000c0c0c0,0xff8aff8aff8aff8a,0x7500750075007500,0xffff8a8affff8a8a,0xffffffff8a8a8a8a,0xff300000ff300000,0xaa8aaa8aaa8aaa8a,0x8a8aaaaa8a8aaaaa,0xffff000030300000,0xfcfc3030fcfc3030,0xffff22aaffff22aa,0xffffffff22aa22aa,0x1050105010501050,0x8a0a8a0a8a0a8a0a,0x30f0000030f0,0xcf0f0000cf0f0000,0x30f030f0,0x8800aaaa8800aaaa,0x33ff00cc33ff00cc,0x33ff33ff00cc00cc,0xff33ff33cc00cc00,0xcc00fcf0cc00fcf0,0xffffcc00cc00cc00,0xcc00cc00ffffcc00,0xcc00ffffcc00cc00,0x5070507050705070,0x5577000055770000,0x3300ffcc3300ffcc,0x33003300ffccffcc,0xffccffcc33003300,0xf0c00000f0c00000,0xaa88aaaaaa88aaaa,0xf0300000f0300000,0xaa22aaaaaa22aaaa,0xf0fc00ccf0fc00cc,0xffff00cc00cc00cc,0xcc00ccffff00cc,0xffff88aaffff88aa,0xffffffff88aa88aa,0x2a0a2a0a2a0a2a0a,0x4050405040504050,0xc0f00000c0f0,0x3f0f00003f0f0000,0xc0f0c0f0,0x2200aaaa2200aaaa,0x3000f0f03000f0f0,0x3300f3f03300f3f0,0xffff330033003300,0x33003300ffff3300,0x3300ffff33003300,0x8a8a0a0a8a8a0a0a,0x3030f0f0,0xaa88aa00aa88aa00,0x3333ffff0000cccc,0xccfc00f0ccfc00f0,0xcc0c0000cc0c0000,0xffccff00cccc0000,0x3333ffff3300ff00,0xcccc0000ffccff00,0xcccc000000cc0000,0xccff00ffcccc0000,0xcc000000cccc0000,0xaa008800aa008800,0x5500770055007700,0xaaaa888800000000,0xffffffffaaaa8888,0xaaaa8888,0x5555777700000000,0x33330000ffffcccc,0xffffcccc33330000,0xa0a2a2a0a0a2a2a,0x5050404050504040,0xaa00aa22aa00aa22,0xff00ccffffcccc,0xffffcccc00ff00cc,0xa0a8a8a0a0a8a8a,0x5050101050501010,0x5500554455005544,0xff00ffcc00000000,0xff00ffcc,0xff00ffcc0000cccc,0xccccff00ffcc,0x7070505070705050,0x2a2a0a0a2a2a0a0a,0xc0c0f0f0,0xff33ff0000000000,0xff33ff00,0x33f300f033f300f0,0xff33ff0033330000,0xccccffffcc00ff00,0x33330000ff33ff00,0x33ff00ff33330000,0xccccffcc0000ff00,0xccffcccc00ff0000,0xff0fff0fcc0ccc0c,0xf0fffff0c0ccccc,0xffff0f0fcccc0c0c,0xffff00ffcccc00cc,0xff00ffffcc00cccc,0xaa00aa00aa22aa22,0xaaaa2222aaaa,0xf0f03030f0f0,0xaa00aa00aa88aa88,0xaaaa8888aaaa,0xf0f0c0c0f0f0,0xf000f0ccfcccfc,0xf0f00000fcfccccc,0xf0f0ccccfcfc,0xff00ccccffcc,0x3333ff330000ff00,0x33ff333300ff0000,0xf5550000f5550000,0xa888a888a888a888,0xfccc0000fccc0000,0xa222a222a222a222,0xf3330000f3330000,0xa000aaaaa000aaaa,0xc000ccccc000cccc,0x88c888c888c888c8,0x2232223222322232,0x44c444c444c444c4,0x55f5000055f50000,0xccfc0000ccfc0000,0xffffffffcc0ccc0c,0xaa0aaaaaaa0aaaaa,0xf000f0ffff00f0,0x3232222232322222,0xc4c44444c4c44444,0xdcdcccccdcdccccc,0x5454444454544444,0xaeaeeeeeaeaeeeee,0x3330330033303300,0xaaa0aa00aaa0aa00,0xccfcccccccfccccc,0xaaaaaaaaa0a00000,0x5555555550500000,0x3333333330300000,0xf0f00000f0000000,0xf0fffff0f00ff00,0xf0f00000fff0ff00,0xf0f0000000f00000,0x4444c4c44444c4c4,0xffffffffaaaa0a0a,0x5555f5f500000000,0x2222a2a22222a2a2,0xffffffffcccc0c0c,0xaa00aaa0aa00aaa0,0xcc00ccc0cc00ccc0,0xf0f0ff00fff0,0xfcfc0000cccc0000,0xf000000ff000000,0xf000ff000000ff00,0xf0f0fff00000ff00,0xcc444444cc444444,0xf0505050f0505050,0xaa888888aa888888,0xf0c0c0c0f0c0c0c0,0xaa222222aa222222,0xaa0a0a0aaa0a0a0a,0xcc0c0c0ccc0c0c0c,0x444444cc444444cc,0xc0c0c0f0c0c0c0f0,0x8888aa888888aa88,0xc0c0f0c0c0c0f0c0,0x2222aa222222aa22,0xa0aaa0a0a0aaa0a,0xc0ccc0c0c0ccc0c,0x2233222222332222,0x44cc444444cc4444,0x50f0505050f05050,0xc0f0c0c0c0f0c0c0,0xeeaaeeeeeeaaeeee,0xffffffffcc00cccc,0x33ff333300000000,0xffcc0000cccc0000,0xff33000033330000,0x8888888888aa88aa,0xc0c0c0c0c0f0c0f0,0xcccc0000ccff0000,0x88888888aa88aa88,0xc0c0c0c0f0c0f0c0,0xcccc0000ffcc0000,0x22222222aa22aa22,0x33330000ff330000,0xa0a0a0aaa0aaa0a,0xf0f0000ff0f0000,0xaaaaaa00aaaa,0xcccccc00cccc,0xf0f0f000f0f0,0xccff0000cccc0000,0xcccccc00cc00cc00,0xaa00aa00aa000000,0xcc00cc00cc000000,0x888888888888aaaa,0xc0c0c0c0c0c0f0f0,0xf000f000f0000000,0xaa00aa00aa00aaaa,0xcc00cc00cc00cccc,0xc0c0c0c0f0f0c0c0,0x22222222aaaa2222,0xa0a0a0aaaaa0a0a,0xc0c0c0ccccc0c0c,0xaa00aa00aaaaaa00,0xcc00cc00cccccc00,0xcc00cccccc00cc00,0xee00ee00ee00ee,0x22002200220022,0xff50ff50ff50ff50,0xaaaa0000,0xeeeeeeeecccccccc,0xffaaffaaff00ff00,0xff00ff00aa00aa,0x30003000300030,0x5544554455445544,0x33000000330000,0xffccffcc00000000,0xffccffcc,0xff33ff33ff00ff00,0xfcccfcccfcccfccc,0xaafaaafaaafaaafa,0xffffffff00f000f0,0xf0f00000,0xffffffff00ff0000,0xffccffcccccccccc,0xcc00cccccccccc,0xffffff00ffff0000,0xccccccccffccffcc,0xccffccffcccccccc,0xff000000ffff0000,0xccccffffcccccccc]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x2e2e2e2e2e2e2e2e
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4,8,32]
def s0_QM:List Nat:=[1,16,64,0x80]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 0x1111 0xffff s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (_:Nat):Nat×Nat:=(65536,65536)
def s0s:=Packed.states g_in3 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [7]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0x6666666666666666
def s1_R:List Nat:=[0,1]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide+kernel)
def s1_PM:List Nat:=[2,4]
def s1_QM:List Nat:=[1,8]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (_:Nat):Nat×Nat:=(65536,65536)
def s1s:=Packed.states g_in2 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_2:=s1s 1 [3]
set_option maxHeartbeats 0 in
theorem s1_l_2:LevelN true s1_T 2 s1_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 0 [0]) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T:Nat:=0x87a287a287a287a2
def s2_R:List Nat:=[0,1,2,3]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0xaa00aa00aa00aa00,3,[1,2],true):=mkSlice (w:=9) s2_B s1_B s1_L (by decide+kernel)
theorem s2_s_1:SliceProp true s2_R s2_T (0xcc00cc00cc00cc00,3,[0,2],true):=mkSlice (w:=10) s2_B s1_B s1_L (by decide+kernel)
theorem s2_s_2:SliceProp true s2_R s2_T (0x3333333333333333,3,[0,3,2],false):=mkSlice (w:=0) s2_B s0_B s0_L (by decide+kernel)
theorem s2_s_3:SliceProp true s2_R s2_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0xaa00aa00aa00aa00,3,[1,2],true),(0xcc00cc00cc00cc00,3,[0,2],true),(0x3333333333333333,3,[0,3,2],false),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s2_s_0
 · exact s2_s_1
 · exact s2_s_2
 · exact s2_s_3
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,5,7,8,9,10,15],[0,2,3,4,6,11,12,13,14])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,32,0x80,0x100,0x200,0x400,0x8000]
def s2_QM:List Nat:=[1,4,8,16,64,0x800,0x1000,0x2000,0x4000]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 4 4 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s2s:=Packed.states g_in4 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 2 [0x16a01f1a134be25]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 4 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
def s2_x_3:=toC16 s2_d_3
set_option maxHeartbeats 0 in
theorem s2_n_3:2=s2_d_3.length:=rfl
def s2_d_4:=s2s 10 [0x8b49a4016be172691f,0x5d3048cc9c03e25005,0x4c31fb42f287d304]
set_option maxHeartbeats 0 in
theorem s2_l_4:LevelN true s2_T 4 s2_d_4:=levelStep_fast (nl:=2) (nx:=s2_x_3) (s2h 2 4 [14]) s2_cfg s2_l_3 s2_n_3 rfl (by decide+kernel)
def s2_x_4:=toC16 s2_d_4
set_option maxHeartbeats 0 in
theorem s2_n_4:10=s2_d_4.length:=rfl
def s2_d_5:=s2s 9 [0x31f0c3e407400e801f,0x7c7e90f86e8f821f23,5]
set_option maxHeartbeats 0 in
theorem s2_l_5:LevelN true s2_T 5 s2_d_5:=levelStep_fast (nl:=10) (nx:=s2_x_4) (s2h 5 4 [0]) s2_cfg s2_l_4 s2_n_4 rfl (by decide+kernel)
def s2_x_5:=toC16 s2_d_5
set_option maxHeartbeats 0 in
theorem s2_n_5:9=s2_d_5.length:=rfl
def s2_d_6:=s2s 1 [15]
set_option maxHeartbeats 0 in
theorem s2_l_6:LevelN true s2_T 6 s2_d_6:=levelStep_fast (nl:=9) (nx:=s2_x_5) (s2h 5 4 [16]) s2_cfg s2_l_5 s2_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T:Nat:=0x6a6a6a6a6a6a6a6a
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s3_B s1_B s1_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s3_s_0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,8,32,64]
def s3_QM:List Nat:=[1,4,16,0x80]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 1 15 4 4 16 0x1111 0xffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (_:Nat):Nat×Nat:=(65536,65536)
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:Nat:=0x1e1e1e1e1e1e1e1e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s4_B s1_B s1_L (by decide+kernel)
def s4_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,4,8,16]
def s4_QM:List Nat:=[1,32,64,0x80]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 1 15 4 4 16 0x1111 0xffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (_:Nat):Nat×Nat:=(65536,65536)
def s4s:=Packed.states g_in3 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [7]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0x3e3e3e3e3e3e3e3e
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s5_B s1_B s1_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[2,4,8,16,32]
def s5_QM:List Nat:=[1,64,0x80]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 1 7 5 3 8 0x1249 0x7fff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (_:Nat):Nat×Nat:=(65536,65536)
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0x1efa1efa1efa1efa
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s6_B s3_B s3_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s6_B s4_B s4_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s6_B s5_B s5_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x5555555555555555,4,[2,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def s6_QM:List Nat:=[1,4,0x100,0x2000,0x4000,0x8000]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (_:Nat):Nat×Nat:=(65536,65536)
def s6s:=Packed.states g_in4 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_5:=s6s 1 [15]
set_option maxHeartbeats 0 in
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 3 [0]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T:Nat:=0xa9a8a9a8a9a8a9a8
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xff00ff00ff00ff00,4,[1,2,0],true):=mkSlice (w:=8) s7_B s4_B s4_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[1,2,0],true)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[3,5,7,8,11,13,15],[0,1,2,4,6,9,10,12,14])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[8,32,0x80,0x100,0x800,0x2000,0x8000]
def s7_QM:List Nat:=[1,2,4,16,64,0x200,0x400,0x1000,0x4000]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (_:Nat):Nat×Nat:=(65536,65536)
def s7s:=Packed.states g_in4 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_4:=s7s 1 [15]
set_option maxHeartbeats 0 in
theorem s7_l_4:LevelN true s7_T 4 s7_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 1 [0]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T:Nat:=0xacacacacacacacac
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
def s8_Z:List SliceD:=[]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=fun _ h=>by cases h
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide+kernel)
def s8_PM:List Nat:=[4,8,32,0x80]
def s8_QM:List Nat:=[1,2,16,64]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 0x1111 0xffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (_:Nat):Nat×Nat:=(65536,65536)
def s8s:=Packed.states g_in3 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_2:=s8s 1 [7]
set_option maxHeartbeats 0 in
theorem s8_l_2:LevelN true s8_T 2 s8_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 0 [0]) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T:Nat:=0x88b088b088b088b0
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s9_B s8_B s8_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s9_B s0_B s0_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[16,32,0x80,0x800,0x8000]
def s9_QM:List Nat:=[1,2,4,8,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (_:Nat):Nat×Nat:=(65544,65544)
def s9s:=Packed.states g_in4 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 2 [0x468d801e]
set_option maxHeartbeats 0 in
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 2 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide+kernel)
def s9_x_3:=toC16 s9_d_3
set_option maxHeartbeats 0 in
theorem s9_n_3:2=s9_d_3.length:=rfl
def s9_d_4:=s9s 1 [15]
set_option maxHeartbeats 0 in
theorem s9_l_4:LevelN true s9_T 4 s9_d_4:=levelStep_fast (nl:=2) (nx:=s9_x_3) (s9h 1 2 [0]) s9_cfg s9_l_3 s9_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T:Nat:=0x2e002e002e002e
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
def s10_Z:List SliceD:=[]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=fun _ h=>by cases h
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide+kernel)
def s10_PM:List Nat:=[2,4,8,32]
def s10_QM:List Nat:=[1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (_:Nat):Nat×Nat:=(65536,65536)
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [15]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 0 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T:Nat:=0xa8aca8aca8aca8ac
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
def s11_Z:List SliceD:=[]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=fun _ h=>by cases h
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide+kernel)
def s11_PM:List Nat:=[4,8,32,0x80,0x800,0x2000,0x8000]
def s11_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (_:Nat):Nat×Nat:=(65536,65536)
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [15]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 0 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0x9898989898989898
def s12_R:List Nat:=[0,1,2]
def s12_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s12_B s1_B s1_L (by decide+kernel)
def s12_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s12_s_0
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[3,4,7],[0,1,2,5,6])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[8,16,0x80]
def s12_QM:List Nat:=[1,2,4,32,64]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 1 1 31 3 5 32 0x421 0x7fff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (_:Nat):Nat×Nat:=(65536,65536)
def s12s:=Packed.states g_in3 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [7]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T:Nat:=0x2c2c2c2c2c2c2c2c
def s13_R:List Nat:=[0,1,2]
def s13_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s13_B s1_B s1_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[4,8,32]
def s13_QM:List Nat:=[1,2,16,64,0x80]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 1 31 3 5 32 0x421 0x7fff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (_:Nat):Nat×Nat:=(65536,65536)
def s13s:=Packed.states g_in3 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 1 [7]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T:Nat:=0x6e6e6e6e6e6e6e6e
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s14_B s1_B s1_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,4,8,32,64]
def s14_QM:List Nat:=[1,16,0x80]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 1 7 5 3 8 0x1249 0x7fff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (_:Nat):Nat×Nat:=(65536,65536)
def s14s:=Packed.states g_in3 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 1 [7]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T:Nat:=0x888893d0888893d0
def s15_R:List Nat:=[0,1,2,3,4]
def s15_E:List (Nat×Nat×Nat):=[(0,4,5),(1,5,7),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xa000a000a000a00,3,[1,4],true):=mkSlice (w:=9) s15_B s1_B s1_L (by decide+kernel)
theorem s15_s_1:SliceProp true s15_R s15_T (0xa0a0a0a0a0a0a0a,4,[1,4,3],false):=mkSlice (w:=1) s15_B s12_B s12_L (by decide+kernel)
theorem s15_s_2:SliceProp true s15_R s15_T (0xf0000000f000,3,[0,1],true):=mkSlice (w:=12) s15_B s1_B s1_L (by decide+kernel)
theorem s15_s_3:SliceProp true s15_R s15_T (0xaa000000aa00,3,[1,2],true):=mkSlice (w:=9) s15_B s1_B s1_L (by decide+kernel)
theorem s15_s_4:SliceProp true s15_R s15_T (0xf000f000f000f00,4,[1,4,0],true):=mkSlice (w:=8) s15_B s14_B s14_L (by decide+kernel)
theorem s15_s_5:SliceProp true s15_R s15_T (0xf0f00000f0f0,4,[3,0,1],true):=mkSlice (w:=4) s15_B s13_B s13_L (by decide+kernel)
theorem s15_s_6:SliceProp true s15_R s15_T (0xaaaa0000aaaa,4,[1,2,3],false):=mkSlice (w:=1) s15_B s12_B s12_L (by decide+kernel)
theorem s15_s_7:SliceProp true s15_R s15_T (0xff00ff00ff00ff,5,[1,0,2,4],false):=mkSlice (w:=0) s15_B s9_B s9_L (by decide+kernel)
theorem s15_s_8:SliceProp true s15_R s15_T (0x555500005555,3,[2,3,1],false):=mkSlice (w:=0) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_9:SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,5,[1,2,4,3],false):=mkSlice (w:=1) s15_B s7_B s7_L (by decide+kernel)
theorem s15_s_10:SliceProp true s15_R s15_T (0xaa00aa00aa00aa00,4,[2,4,1],true):=mkSlice (w:=9) s15_B s4_B s4_L (by decide+kernel)
theorem s15_s_11:SliceProp true s15_R s15_T (0x333300003333,3,[3,2,0],false):=mkSlice (w:=0) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_12:SliceProp true s15_R s15_T (0x5555555555555555,4,[2,3,1,4],false):=mkSlice (w:=0) s15_B s10_B s10_L (by decide+kernel)
theorem s15_s_13:SliceProp true s15_R s15_T (0xf000f000f000f000,4,[4,0,1],true):=mkSlice (w:=12) s15_B s5_B s5_L (by decide+kernel)
theorem s15_s_14:SliceProp true s15_R s15_T (0xcccccccccccccccc,4,[0,2,4,3],false):=mkSlice (w:=2) s15_B s11_B s11_L (by decide+kernel)
theorem s15_s_15:SliceProp true s15_R s15_T (0xffff0000ffff,7,[2,0,1,3],false):=mkSlice (w:=0) s15_B s2_B s2_L (by decide+kernel)
theorem s15_s_16:SliceProp true s15_R s15_T (0xcc00cc00cc00cc,3,[0,2,4],false):=mkSlice (w:=2) s15_B s8_B s8_L (by decide+kernel)
theorem s15_s_17:SliceProp true s15_R s15_T (0xff00ff00ff00ff00,6,[4,2,1,0],true):=mkSlice (w:=8) s15_B s6_B s6_L (by decide+kernel)
theorem s15_s_18:SliceProp true s15_R s15_T (0x3333333333333333,4,[3,2,0,4],false):=mkSlice (w:=0) s15_B s10_B s10_L (by decide+kernel)
theorem s15_s_19:SliceProp true s15_R s15_T (0xf000f000f000f0,3,[4,0,1],true):=mkSlice (w:=4) s15_B s0_B s0_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xa000a000a000a00,3,[1,4],true),(0xa0a0a0a0a0a0a0a,4,[1,4,3],false),(0xf0000000f000,3,[0,1],true),(0xaa000000aa00,3,[1,2],true),(0xf000f000f000f00,4,[1,4,0],true),(0xf0f00000f0f0,4,[3,0,1],true),(0xaaaa0000aaaa,4,[1,2,3],false),(0xff00ff00ff00ff,5,[1,0,2,4],false),(0x555500005555,3,[2,3,1],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,4,3],false),(0xaa00aa00aa00aa00,4,[2,4,1],true),(0x333300003333,3,[3,2,0],false),(0x5555555555555555,4,[2,3,1,4],false),(0xf000f000f000f000,4,[4,0,1],true),(0xcccccccccccccccc,4,[0,2,4,3],false),(0xffff0000ffff,7,[2,0,1,3],false),(0xcc00cc00cc00cc,3,[0,2,4],false),(0xff00ff00ff00ff00,6,[4,2,1,0],true),(0x3333333333333333,4,[3,2,0,4],false),(0xf000f000f000f0,3,[4,0,1],true)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s15_s_0
 · exact s15_s_1
 · exact s15_s_2
 · exact s15_s_3
 · exact s15_s_4
 · exact s15_s_5
 · exact s15_s_6
 · exact s15_s_7
 · exact s15_s_8
 · exact s15_s_9
 · exact s15_s_10
 · exact s15_s_11
 · exact s15_s_12
 · exact s15_s_13
 · exact s15_s_14
 · exact s15_s_15
 · exact s15_s_16
 · exact s15_s_17
 · exact s15_s_18
 · exact s15_s_19
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[(0,1,2)]),(15,[(0,0,1)]),(16,[]),(17,[]),(18,[]),(15,[(2,1,2)]),(15,[(2,0,2)]),(15,[(3,2,3)]),(15,[]),(15,[(0,2,3)]),(15,[(0,0,2)]),(15,[(0,1,2),(3,4,3)]),(15,[(2,0,2),(3,4,3)]),(15,[(0,0,1),(3,4,3)]),(15,[(0,0,1),(1,4,2)]),(19,[]),(7,[(0,0,1)])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[4,6,7,8,9,12,15,19,23,27,31],[0,1,2,3,5,10,11,13,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[16,64,0x80,0x100,0x200,0x1000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def s15_QM:List Nat:=[1,2,4,8,32,0x400,0x800,0x2000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 32 32 0x1fffff 11 21 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65540,7) else (30,7)) else (32,6)) else (bif bt v 5 then (31,6) else (20,6))) else (bif bt v 4 then (bif bt v 5 then (15,6) else (13,6)) else (18,5))) else (bif bt v 3 then (bif bt v 4 then (11,5) else (8,5)) else (bif bt v 4 then (6,5) else (3,5)))) else (bif bt v 2 then (bif bt v 3 then (65541,4) else (19,4)) else (bif bt v 3 then (17,4) else (14,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (12,4) else (7,4)) else (65544,3)) else (bif bt v 2 then (65542,3) else (65537,3))))
def s15s:=Packed.states g_in5 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_5:=s15s 9 [0x46c013ba0f803e8076,0x27bad88d93c8d40178,0x1476236ebe4711b75d,0xcdbb09593]
set_option maxHeartbeats 0 in
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s15h 5 32 [0x1323feb]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide+kernel)
def s15_x_5:=toC16 s15_d_5
set_option maxHeartbeats 0 in
theorem s15_n_5:9=s15_d_5.length:=rfl
def s15_d_6:=s15s 40 [0x8802b934802f80205e,0xcf86e01f15c03e2f84,0x7c0402f06005efc00b,0xd0038be30017438401,0xd9102f3b1902f801c5,0x1c40ba308174806e97,0x1789c8dc2047e2d63f,0xd98fdd947e98e3f11b,0x4761da3f2bd1fe61f8,0xb1f870822d8b08ed32,0xa618fdd9c7c3363e19,0xe18637081ba5b7691b,0x5a8fc2c47]
set_option maxHeartbeats 0 in
theorem s15_l_6:LevelN true s15_T 6 s15_d_6:=levelStep_fast (nl:=9) (nx:=s15_x_5) (s15h 86 32 [0x60afd77dec36ee7e3b,0x7a5f98a58f4c2bf96d,0xb3b2d1472f11aaced6,0x2c9c1d7d6db688c462,0x40b8f37061b4d96621,0xdb97dba3a9a4aad3]) s15_cfg s15_l_5 s15_n_5 rfl (by decide+kernel)
def s15_x_6:=toC16 s15_d_6
set_option maxHeartbeats 0 in
theorem s15_n_6:40=s15_d_6.length:=rfl
def s15_d_7:=s15s 18 [0x3f643f203ffc3f003f,0xfe00fc8cc7e7aa3f0c,0xf0e11f821f86a8ff10,0x7e387e307e107e1ba3,0x57c7f48]
set_option maxHeartbeats 0 in
theorem s15_l_7:LevelN true s15_T 7 s15_d_7:=levelStep_fast (nl:=40) (nx:=s15_x_6) (s15h 101 32 [0x4a13e3708e18e4078e,0xfc7cb288377fa67b68,0xd1ecf7630f096c0923,0x491921b11897684901,0x203829141c1e842560,0xba2ec32d24e450c3ac,0xd04dc3918c0cba6d8e,0x3331875c6c72]) s15_cfg s15_l_6 s15_n_6 rfl (by decide+kernel)
def s15_x_7:=toC16 s15_d_7
set_option maxHeartbeats 0 in
theorem s15_n_7:18=s15_d_7.length:=rfl
def s15_d_8:=s15s 1 [31]
set_option maxHeartbeats 0 in
theorem s15_l_8:LevelN true s15_T 8 s15_d_8:=levelStep_fast (nl:=18) (nx:=s15_x_7) (s15h 12 32 [0x9244a038492]) s15_cfg s15_l_7 s15_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 9 := lowSearch s15_B s15_l_8 (by decide +kernel)

def s16_T:Nat:=0x9993d8d09993d8d0
def s16_R:List Nat:=[0,1,2,3,4]
def s16_E:List (Nat×Nat×Nat):=[(0,4,5),(1,5,7),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xff00ff00ff00ff,7,[2,0,1,4],false):=mkSlice (w:=0) s16_B s2_B s2_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xff00ff00ff00ff,7,[2,0,1,4],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[4,6,7,11,12,14,15,16,17,20,23,24,27,28,31],[0,1,2,3,5,8,9,10,13,18,19,21,22,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[16,64,0x80,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x100000,0x800000,0x1000000,0x8000000,0x10000000,0x80000000]
def s16_QM:List Nat:=[1,2,4,8,32,0x100,0x200,0x400,0x2000,0x40000,0x80000,0x200000,0x400000,0x2000000,0x4000000,0x20000000,0x40000000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 1 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (_:Nat):Nat×Nat:=(65536,65536)
def s16s:=Packed.states g_in5 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_7:=s16s 1 [31]
set_option maxHeartbeats 0 in
theorem s16_l_7:LevelN true s16_T 7 s16_d_7:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 1 [0]) s16_cfg (LevelN_nil true s16_T 6) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T:Nat:=0xac80ac80ac80ac8
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,3,[1,3,2],false):=mkSlice (w:=1) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s17_B s0_B s0_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,3,2],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s17_s_0
 · exact s17_s_1
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[8,64,0x80,0x200,0x800]
def s17_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (_:Nat):Nat×Nat:=(65544,65544)
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 2 [0x341d2331e]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 2 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
def s17_x_3:=toC16 s17_d_3
set_option maxHeartbeats 0 in
theorem s17_n_3:2=s17_d_3.length:=rfl
def s17_d_4:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nl:=2) (nx:=s17_x_3) (s17h 1 2 [0]) s17_cfg s17_l_3 s17_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T:Nat:=0xa8cca8cca8cca8cc
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
def s18_Z:List SliceD:=[]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=fun _ h=>by cases h
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide+kernel)
def s18_PM:List Nat:=[4,8,64,0x80,0x800,0x2000,0x8000]
def s18_QM:List Nat:=[1,2,16,32,0x100,0x200,0x400,0x1000,0x4000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (_:Nat):Nat×Nat:=(65536,65536)
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 0 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T:Nat:=0x88b0d0f088b0d0f0
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,12,13),(1,13,15),(2,0,4),(3,5,13),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,4,[1,2,4,3],false):=mkSlice (w:=1) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s19_B s9_B s9_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0xff00ff00ff00ff00,5,[1,0,2,4],false):=mkSlice (w:=8) s19_B s9_B s9_L (by decide+kernel)
theorem s19_s_4:SliceProp true s19_R s19_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s19_B s8_B s8_L (by decide+kernel)
theorem s19_s_5:SliceProp true s19_R s19_T (0xaaaa0000aaaa0000,3,[1,2,3],false):=mkSlice (w:=17) s19_B s8_B s8_L (by decide+kernel)
theorem s19_s_6:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,5,[3,4,1,0],true):=mkSlice (w:=4) s19_B s17_B s17_L (by decide+kernel)
theorem s19_s_7:SliceProp true s19_R s19_T (0xf000f000f000f000,3,[4,0,1],true):=mkSlice (w:=12) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_8:SliceProp true s19_R s19_T (0xf0f00000f0f00000,3,[3,1,0],true):=mkSlice (w:=20) s19_B s0_B s0_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,4,3],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xff00ff00ff00ff00,5,[1,0,2,4],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xaaaa0000aaaa0000,3,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,5,[3,4,1,0],true),(0xf000f000f000f000,3,[4,0,1],true),(0xf0f00000f0f00000,3,[3,1,0],true)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
 · exact s19_s_2
 · exact s19_s_3
 · exact s19_s_4
 · exact s19_s_5
 · exact s19_s_6
 · exact s19_s_7
 · exact s19_s_8
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(2,[(0,0,1)]),(3,[(0,0,1)]),(6,[(2,1,3)]),(6,[(2,0,2)]),(3,[(2,2,3)]),(2,[(2,2,3)])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[4,5,6,7,12,14,15,20,21,23,27,31],[0,1,2,3,8,9,10,11,13,16,17,18,19,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[16,32,64,0x80,0x1000,0x4000,0x8000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def s19_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x800,0x2000,0x10000,0x20000,0x40000,0x80000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 15 15 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (20,7) else (18,7)) else (26,6)) else (bif bt v 5 then (19,6) else (17,6))) else (bif bt v 4 then (bif bt v 5 then (13,6) else (12,6)) else (bif bt v 5 then (11,6) else (10,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (9,6) else (1,6)) else (5,5)) else (bif bt v 4 then (4,5) else (2,5)))) else (bif bt v 2 then (bif bt v 3 then (6,4) else (3,4)) else (65544,3))) else (bif bt v 1 then (bif bt v 2 then (65542,3) else (65541,3)) else (65537,2)))
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_4:=s19s 20 [0xd821e089a2c62fc037,0x90e3a1eb862b1a5840,0x3549d8bd139dac5f89,0x6199db476183b4b9e8,0xa9ab455c4392536189,0xd8211d2e3b78ded222,0xd0e492d81a1c657711,0]
set_option maxHeartbeats 0 in
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s19h 2 15 [0x1fb]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide+kernel)
def s19_x_4:=toC16 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4:20=s19_d_4.length:=rfl
abbrev s19L5:=LevelN true s19_T 5
theorem s19g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 4 15 15 20 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_4 Wp hs=true):s19L5 Wp:=levelStep_fast (nl:=20) (nx:=s19_x_4) hs s19_cfg s19_l_4 s19_n_4 rfl h
def s19d5_0:=s19s 40 [0xef87e2123f2c3f283f,0xbc18017ab0fc2a47,0x2e800d52f62005e01,0x445d3400ba00217410,0xe3fa83f003f1b51f80,0x840bc20817843c5e21,0xfde0fcd102e82205d5,0x22f06645e3d71b9eb8,0x23f6438ba31917713,0xf0a51f89c8fccfc7e1,0x17fa1f86f44f11b0c4,0x306a97b1062f7a]
set_option maxHeartbeats 0 in
theorem s19l5_0:s19L5 s19d5_0:=s19g5 (s19h 24 15 [0xc5de3f99e767638fd9,0x140a33ce7f1]) (by decide+kernel)
def s19d5_1:=s19s 40 [0x8ff30fc32c2f080c5e,0xbf1f8f98ff1402f3b9,0xc2311784ec7e5823f2,0x5e9622be21c57c4b0b,0xd1e8768fcaf47ac311,0x1363f40209e2c23f0e,0x3cd2c27bba8fc3ec7e,0xc115c6747f287ec161,0x7f686f687e0ad15c35,0x71746022e8438fc32c,0xc41f82445d3408ba08,0x2c31f9a085d1111f]
set_option maxHeartbeats 0 in
theorem s19l5_1:s19L5 s19d5_1:=s19g5 (s19h 20 25 [0xaebcefbf9cd2c7ff9d,0xd24120]) (by decide+kernel)
def s19d5_2:=s19s 25 [0xf85a8fe90c2b9a185d,0xc573438ba1e63f0cd1,0xb147e18a3f1031fb01,0xe6823e60689e80d13c,0x63f1291f88e8f84747,0x371fb0404f6148ae68,0x7247eeeec0b63ea3f2,0xe48ed80e496c]
set_option maxHeartbeats 0 in
theorem s19l5_2:s19L5 s19d5_2:=s19g5 (s19h 15 33 [0x6eeb77dcd4c04b8217,0x2981]) (by decide+kernel)
def s19_d_5:=(s19d5_0 ++ (s19d5_1 ++ s19d5_2))
theorem s19_l_5:s19L5 s19_d_5:=(LevelN_append s19l5_0 (LevelN_append s19l5_1 s19l5_2))
def s19_x_5:=toC16 s19_d_5
set_option maxHeartbeats 0 in
theorem s19_n_5:105=s19_d_5.length:=by decide+kernel
def s19_d_6:=s19s 19 [0x3f643f203ffc3f003f,0x7e1aa3fc43f803f0c,0xe307e107e087eb07e2,0x7f487e887e687e387,0xc07e8]
set_option maxHeartbeats 0 in
theorem s19_l_6:LevelN true s19_T 6 s19_d_6:=levelStep_fast (nl:=105) (nx:=s19_x_5) (s19h 193 15 [0x9a4d6473d92d832a74,0x92daca9ae894388e66,0x5d09db47f046152776,0x22b94606779078932c,0x5de4b30cb534925515,0x58a69844726cb4b4c6,0xaaf36c3fc4e5a2994e,0xcb4cf1f073d248c953,0x48737c0e6685d0cdd4,0xa348e33a0e978bc5cb,0xb0e6684a2956bd362c,0xc791ecaf67d0314d4,0xec33c28a746f27da34,0x193a27514ae414c932]) s19_cfg s19_l_5 s19_n_5 rfl (by decide+kernel)
def s19_x_6:=toC16 s19_d_6
set_option maxHeartbeats 0 in
theorem s19_n_6:19=s19_d_6.length:=rfl
def s19_d_7:=s19s 1 [31]
set_option maxHeartbeats 0 in
theorem s19_l_7:LevelN true s19_T 7 s19_d_7:=levelStep_fast (nl:=19) (nx:=s19_x_6) (s19h 13 15 [0x9248ca9d09]) s19_cfg s19_l_6 s19_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T:Nat:=0x3cec3cec3cec3cec
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s20_B s3_B s3_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s20_B s5_B s5_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s20_B s14_B s14_L (by decide+kernel)
theorem s20_s_3:SliceProp true s20_R s20_T (0x5500550055005500,3,[1,2],false):=mkSlice (w:=8) s20_B s1_B s1_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5500550055005500,3,[1,2],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
 · exact s20_s_3
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s20_QM:List Nat:=[1,2,16,0x100,0x200,0x4000,0x8000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (_:Nat):Nat×Nat:=(65536,65536)
def s20s:=Packed.states g_in4 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_5:=s20s 1 [15]
set_option maxHeartbeats 0 in
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 4 [0]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T:Nat:=0x2ac02ac02ac02ac0
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,4,[3,1,2],false):=mkSlice (w:=1) s21_B s3_B s3_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[3,1,2],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[64,0x80,0x200,0x800,0x2000]
def s21_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (_:Nat):Nat×Nat:=(65536,65536)
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 1 [15]
set_option maxHeartbeats 0 in
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 1 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T:Nat:=0xefa0efa0efa0efa
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s22_B s5_B s5_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800]
def s22_QM:List Nat:=[1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (_:Nat):Nat×Nat:=(65536,65536)
def s22s:=Packed.states g_in4 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_4:=s22s 1 [15]
set_option maxHeartbeats 0 in
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 1 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T:Nat:=0xaeef0c00aeef0c0
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,16,17),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0x8800880088008800,3,[2,4],false):=mkSlice (w:=11) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0xcc00cc00cc00cc00,4,[0,2,4],false):=mkSlice (w:=10) s23_B s13_B s13_L (by decide+kernel)
theorem s23_s_2:SliceProp true s23_R s23_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_3:SliceProp true s23_R s23_T (0x5555555555555555,5,[1,2,3,4],false):=mkSlice (w:=0) s23_B s17_B s17_L (by decide+kernel)
theorem s23_s_4:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,5,[1,0,3,4],false):=mkSlice (w:=4) s23_B s22_B s22_L (by decide+kernel)
theorem s23_s_5:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,6,[1,4,2,3],false):=mkSlice (w:=1) s23_B s20_B s20_L (by decide+kernel)
theorem s23_s_6:SliceProp true s23_R s23_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false):=mkSlice (w:=5) s23_B s5_B s5_L (by decide+kernel)
theorem s23_s_7:SliceProp true s23_R s23_T (0x3030303030303030,4,[0,3,4],false):=mkSlice (w:=4) s23_B s13_B s13_L (by decide+kernel)
theorem s23_s_8:SliceProp true s23_R s23_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s23_B s13_B s13_L (by decide+kernel)
theorem s23_s_9:SliceProp true s23_R s23_T (0x8888888888888888,4,[2,4,3],false):=mkSlice (w:=3) s23_B s14_B s14_L (by decide+kernel)
theorem s23_s_10:SliceProp true s23_R s23_T (0x4444444444444444,3,[2,4,3],false):=mkSlice (w:=2) s23_B s0_B s0_L (by decide+kernel)
theorem s23_s_11:SliceProp true s23_R s23_T (0x2222222222222222,4,[4,2,3],false):=mkSlice (w:=1) s23_B s3_B s3_L (by decide+kernel)
theorem s23_s_12:SliceProp true s23_R s23_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s23_B s21_B s21_L (by decide+kernel)
theorem s23_s_13:SliceProp true s23_R s23_T (0x2200220022002200,3,[2,4],false):=mkSlice (w:=9) s23_B s1_B s1_L (by decide+kernel)
def s23_Z:List SliceD:=[(0x8800880088008800,3,[2,4],false),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0x2020202020202020,3,[3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[1,0,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,4,2,3],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0x3030303030303030,4,[0,3,4],false),(0x3300330033003300,4,[0,2,4],false),(0x8888888888888888,4,[2,4,3],false),(0x4444444444444444,3,[2,4,3],false),(0x2222222222222222,4,[4,2,3],false),(0x3333333333333333,5,[0,2,3,4],false),(0x2200220022002200,3,[2,4],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
 · exact s23_s_2
 · exact s23_s_3
 · exact s23_s_4
 · exact s23_s_5
 · exact s23_s_6
 · exact s23_s_7
 · exact s23_s_8
 · exact s23_s_9
 · exact s23_s_10
 · exact s23_s_11
 · exact s23_s_12
 · exact s23_s_13
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(3,[(2,0,2)]),(3,[(2,1,3)])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[6,7,12,13,14,15,17,18,19,21,22,23,25,27],[0,1,2,3,4,5,8,9,10,11,16,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[64,0x80,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def s23_QM:List Nat:=[1,2,4,8,16,32,0x100,0x200,0x400,0x800,0x10000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 16 16 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (33,5) else (29,5)) else (bif bt v 4 then (27,5) else (21,5))) else (bif bt v 3 then (bif bt v 4 then (19,5) else (16,5)) else (bif bt v 4 then (10,5) else (8,5)))) else (bif bt v 2 then (bif bt v 3 then (65542,4) else (38,4)) else (65541,3))) else (bif bt v 1 then (65544,2) else (65537,2)))
def s23s:=Packed.states g_in5 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_4:=s23s 6 [0x7791f1ec8f24301074,0xc84b6068a559099655,0x145]
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 16 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide+kernel)
def s23_x_4:=toC16 s23_d_4
set_option maxHeartbeats 0 in
theorem s23_n_4:6=s23_d_4.length:=rfl
def s23_d_5:=s23s 25 [0xd4841784342e48105c,0x798082f08c85e4020b,0x2ac8c85d9080ba2231,0x1f9a18fe916397a430,0xb216c5147eefa3f77b,0x2c91fa0c85b6148af4,0xc7247e9963f147c85e,0xb2c7e29318bcc2315]
set_option maxHeartbeats 0 in
theorem s23_l_5:LevelN true s23_T 5 s23_d_5:=levelStep_fast (nl:=6) (nx:=s23_x_4) (s23h 13 16 [0x41d9d8cb26b8893]) s23_cfg s23_l_4 s23_n_4 rfl (by decide+kernel)
def s23_x_5:=toC16 s23_d_5
set_option maxHeartbeats 0 in
theorem s23_n_5:25=s23_d_5.length:=rfl
def s23_d_6:=s23s 8 [0x3fa43f683d903d103e,0x8c3f603fc83f40]
set_option maxHeartbeats 0 in
theorem s23_l_6:LevelN true s23_T 6 s23_d_6:=levelStep_fast (nl:=25) (nx:=s23_x_5) (s23h 43 16 [0xf9f2e49dd504824b2a,0x4525ec8cff5384868f,0x1496a88f5e31]) s23_cfg s23_l_5 s23_n_5 rfl (by decide+kernel)
def s23_x_6:=toC16 s23_d_6
set_option maxHeartbeats 0 in
theorem s23_n_6:8=s23_d_6.length:=rfl
def s23_d_7:=s23s 1 [31]
set_option maxHeartbeats 0 in
theorem s23_l_7:LevelN true s23_T 7 s23_d_7:=levelStep_fast (nl:=8) (nx:=s23_x_6) (s23h 6 16 [0x5564]) s23_cfg s23_l_6 s23_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T:Nat:=0x99b899b899b899b8
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xf000f000f000f000,3,[0,1],true):=mkSlice (w:=12) s24_B s1_B s1_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0x3333333333333333,3,[2,3,0],false):=mkSlice (w:=0) s24_B s0_B s0_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s24_B s12_B s12_L (by decide+kernel)
theorem s24_s_3:SliceProp true s24_R s24_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s24_B s8_B s8_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xf000f000f000f000,3,[0,1],true),(0x3333333333333333,3,[2,3,0],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
 · exact s24_s_3
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[3,4,5,7,8,11,12,15],[0,1,2,6,9,10,13,14])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[8,16,32,0x80,0x100,0x800,0x1000,0x8000]
def s24_QM:List Nat:=[1,2,4,64,0x200,0x400,0x2000,0x4000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 4 4 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65537,1))
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_4:=s24s 3 [0x385c80ffe1f]
set_option maxHeartbeats 0 in
theorem s24_l_4:LevelN true s24_T 4 s24_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 4 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide+kernel)
def s24_x_4:=toC16 s24_d_4
set_option maxHeartbeats 0 in
theorem s24_n_4:3=s24_d_4.length:=rfl
def s24_d_5:=s24s 1 [15]
set_option maxHeartbeats 0 in
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nl:=3) (nx:=s24_x_4) (s24h 2 4 [1]) s24_cfg s24_l_4 s24_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T:Nat:=0x8fa08fa08fa08fa
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
def s25_Z:List SliceD:=[]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=fun _ h=>by cases h
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,16,32,64,0x80,0x800]
def s25_QM:List Nat:=[1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (_:Nat):Nat×Nat:=(65536,65536)
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 0 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T:Nat:=0x83838b8083838b80
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xff000000ff000000,4,[1,2,0],true):=mkSlice (w:=24) s26_B s14_B s14_L (by decide+kernel)
theorem s26_s_1:SliceProp true s26_R s26_T (0xaa00aa00aa00aa00,4,[4,2,1],true):=mkSlice (w:=9) s26_B s13_B s13_L (by decide+kernel)
theorem s26_s_2:SliceProp true s26_R s26_T (0xaa000000aa000000,3,[1,2],true):=mkSlice (w:=25) s26_B s1_B s1_L (by decide+kernel)
theorem s26_s_3:SliceProp true s26_R s26_T (0xaa00aa00aa00aa,4,[1,2,4],false):=mkSlice (w:=1) s26_B s12_B s12_L (by decide+kernel)
theorem s26_s_4:SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f,4,[3,0,4,1],false):=mkSlice (w:=0) s26_B s25_B s25_L (by decide+kernel)
theorem s26_s_5:SliceProp true s26_R s26_T (0xffff0000ffff,5,[0,1,3,2],false):=mkSlice (w:=0) s26_B s9_B s9_L (by decide+kernel)
theorem s26_s_6:SliceProp true s26_R s26_T (0xa0a0a0a0a0a0a0a,3,[3,4,1],false):=mkSlice (w:=1) s26_B s0_B s0_L (by decide+kernel)
theorem s26_s_7:SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s26_B s24_B s24_L (by decide+kernel)
theorem s26_s_8:SliceProp true s26_R s26_T (0xff000000ff00,3,[2,1,0],true):=mkSlice (w:=8) s26_B s0_B s0_L (by decide+kernel)
theorem s26_s_9:SliceProp true s26_R s26_T (0xff000000ff0000,4,[1,2,0],true):=mkSlice (w:=16) s26_B s14_B s14_L (by decide+kernel)
theorem s26_s_10:SliceProp true s26_R s26_T (0xaa000000aa0000,3,[1,2],true):=mkSlice (w:=17) s26_B s1_B s1_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xff000000ff000000,4,[1,2,0],true),(0xaa00aa00aa00aa00,4,[4,2,1],true),(0xaa000000aa000000,3,[1,2],true),(0xaa00aa00aa00aa,4,[1,2,4],false),(0xf0f0f0f0f0f0f0f,4,[3,0,4,1],false),(0xffff0000ffff,5,[0,1,3,2],false),(0xa0a0a0a0a0a0a0a,3,[3,4,1],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xff000000ff00,3,[2,1,0],true),(0xff000000ff0000,4,[1,2,0],true),(0xaa000000aa0000,3,[1,2],true)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s26_s_0
 · exact s26_s_1
 · exact s26_s_2
 · exact s26_s_3
 · exact s26_s_4
 · exact s26_s_5
 · exact s26_s_6
 · exact s26_s_7
 · exact s26_s_8
 · exact s26_s_9
 · exact s26_s_10
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(5,[(0,0,1)]),(7,[(1,0,1)]),(8,[]),(9,[]),(7,[]),(10,[]),(7,[(3,1,3)]),(7,[(2,0,1)]),(5,[(2,2,3)])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[7,8,9,11,15,16,17,23,24,25,31],[0,1,2,3,4,5,6,10,12,13,14,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[0x80,0x100,0x200,0x800,0x8000,0x10000,0x20000,0x800000,0x1000000,0x2000000,0x80000000]
def s26_QM:List Nat:=[1,2,4,8,16,32,64,0x400,0x1000,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 16 16 0x1fffff 11 21 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (22,7) else (18,7)) else (65536,6)) else (bif bt v 5 then (21,6) else (20,6))) else (bif bt v 4 then (bif bt v 5 then (19,6) else (17,6)) else (bif bt v 5 then (12,6) else (9,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (3,6) else (0,6)) else (14,5)) else (bif bt v 4 then (8,5) else (7,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (6,5) else (4,5)) else (5,4)) else (65544,3))) else (bif bt v 1 then (bif bt v 2 then (65542,3) else (65537,3)) else (65541,2)))
def s26s:=Packed.states g_in5 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 5 [0xd0e100296800099a58,0xe1ba800e12cd007016,0x59e1ba70002962b]
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 16 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide+kernel)
def s26_x_3:=toC16 s26_d_3
set_option maxHeartbeats 0 in
theorem s26_n_3:5=s26_d_3.length:=rfl
def s26_d_4:=s26s 39 [0x34800dd3c070802878,0x160dd3c070804cf3c1,0x200374f01c20801e00,0x57ce82da1c200e81c,0x2cd83ee1c200d81c20,0xc74241c200e81c2005,0x3a0b6800dd3a070808,0xfb800dd360015f0dd,0x9000dd3a0014b0dd36,0xda0052ccc0037631d0,0xb3cac0052c57ccc2,0x8a68dd3147659a00ac,0xe5616d19b2b022cf29,0xa59387dc66c9c3362b,0x8cdc62b1219b2b0cd8,0xc259a5316d0e114b31,0x86e94c52c57c374c61,0x2c6f1231589442b167,0xb34214c7]
set_option maxHeartbeats 0 in
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nl:=5) (nx:=s26_x_3) (s26h 15 16 [0x77ebbf3f75d6e57402,63]) s26_cfg s26_l_3 s26_n_3 rfl (by decide+kernel)
def s26_x_4:=toC16 s26_d_4
set_option maxHeartbeats 0 in
theorem s26_n_4:39=s26_d_4.length:=rfl
abbrev s26L5:=LevelN true s26_T 5
theorem s26g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s26_T 4 16 16 39 0x1fffff 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s26_PM s26_QM s26_C16 s26_K16 s26_t.perms s26_x_4 Wp hs=true):s26L5 Wp:=levelStep_fast (nl:=39) (nx:=s26_x_4) hs s26_cfg s26_l_4 s26_n_4 rfl h
def s26d5_0:=s26s 40 [0x4cf2f134802f00285e,0x200bc0801780162f00,0xb800374bc1c200b81c,0x16d00560010bc00374,0x964e1f7004e002be56,0x116c0462b120056002,0x65e0518ae48115c384,0x7086e96c66c7c1c233,0xe1c22be5716d0e12b8,0x2b8708a593c7dc3849,0x40dd2d870c62b920e1,0xe2be1ba5716d0dd2b8,0x2b8a586e93c7dc3749,0x2bc41f06ec62b920dd,0xc5b452c8e12315c904,0xa58af91]
set_option maxHeartbeats 0 in
theorem s26l5_0:s26L5 s26d5_0:=s26g5 (s26h 117 16 [0x50e75a1cf35d991ceb,0xbcefbc937afafd447f,0x8a752c4a7f1cf324ee,0x64c90600885031cea5,0x29fef24cc723a3d0a0,0xb8030b6ea05f754319,0x7913c5350a415c9482,0xe21691ca88e500962,0x9d2793e6b8530e421d,2]) (by decide+kernel)
def s26d5_1:=s26s 2 [0xb346e59e37]
set_option maxHeartbeats 0 in
theorem s26l5_1:s26L5 s26d5_1:=s26g5 (s26h 8 36 [0x7c740193e0143e8a6,0x367c03]) (by decide+kernel)
def s26_d_5:=(s26d5_0 ++ s26d5_1)
theorem s26_l_5:s26L5 s26_d_5:=(LevelN_append s26l5_0 s26l5_1)
def s26_x_5:=toC16 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5:42=s26_d_5.length:=by decide+kernel
def s26_d_6:=s26s 11 [0x3747e1c23f043f003e,0xe2f15f1b8b68dc20fc,0x230dc90dc52c5e3e]
set_option maxHeartbeats 0 in
theorem s26_l_6:LevelN true s26_T 6 s26_d_6:=levelStep_fast (nl:=42) (nx:=s26_x_5) (s26h 98 16 [0xa2bdacfe92492470c9,0xcab7d9202d3503fef9,0xb0d278a65ab7dcd86a,0xa6f170d656fb9aea24,0x6f259a0f1a6f2ee0f1,0xe70d35956555ba0f1a,0xa98c685b19c008dadc,0x541ce0be358]) s26_cfg s26_l_5 s26_n_5 rfl (by decide+kernel)
def s26_x_6:=toC16 s26_d_6
set_option maxHeartbeats 0 in
theorem s26_n_6:11=s26_d_6.length:=rfl
def s26_d_7:=s26s 1 [31]
set_option maxHeartbeats 0 in
theorem s26_l_7:LevelN true s26_T 7 s26_d_7:=levelStep_fast (nl:=11) (nx:=s26_x_6) (s26h 9 16 [0x92bda250]) s26_cfg s26_l_6 s26_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T:Nat:=0x8880a8f08880a8f0
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xffff0000ffff,4,[0,2,1,3],false):=mkSlice (w:=0) s27_B s18_B s18_L (by decide+kernel)
theorem s27_s_1:SliceProp true s27_R s27_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s27_B s11_B s11_L (by decide+kernel)
theorem s27_s_2:SliceProp true s27_R s27_T (0xcccc0000cccc,3,[0,2,3],false):=mkSlice (w:=2) s27_B s8_B s8_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xffff0000ffff,4,[0,2,1,3],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xcccc0000cccc,3,[0,2,3],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s27_s_0
 · exact s27_s_1
 · exact s27_s_2
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[4,5,6,7,11,13,15,23,27,31],[0,1,2,3,8,9,10,12,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[16,32,64,0x80,0x800,0x2000,0x8000,0x800000,0x8000000,0x80000000]
def s27_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 3 3 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (11,5) else (10,5)) else (bif bt v 4 then (9,5) else (7,5))) else (bif bt v 3 then (bif bt v 4 then (6,5) else (5,5)) else (65541,4))) else (bif bt v 2 then (65542,3) else (65537,3))) else (65544,1))
def s27s:=Packed.states g_in5 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 10 [0xc8680027254005a249,0x49ac01305840160300,0x68e425082e4219ed8b,0x26ae426269e424a]
set_option maxHeartbeats 0 in
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 3 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide+kernel)
def s27_x_3:=toC16 s27_d_3
set_option maxHeartbeats 0 in
theorem s27_n_3:10=s27_d_3.length:=rfl
abbrev s27L4:=LevelN true s27_T 4
theorem s27g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s27_T 3 3 3 10 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s27_PM s27_QM s27_C16 s27_K16 s27_t.perms s27_x_3 Wp hs=true):s27L4 Wp:=levelStep_fast (nl:=10) (nx:=s27_x_3) hs s27_cfg s27_l_3 s27_n_3 rfl h
def s27d4_0:=s27s 40 [0x1589a14e009a14e2f,0x98801700402e06005c,0x224b829e00b800354b,0x801e80c84d40009a00,0x4b1391b8828dc86426,0x46eefe374c71e86c8,0x33c84b78517bc18bde,0x8ec3b47a23e3dcc3d2,0x4847a4d62f1611da64,0x377212de1c5e0b212c,0x7cf162f08b1dbc48ec,0xc84b4d31ebc68f9344,0xf1e2f16d]
set_option maxHeartbeats 0 in
theorem s27l4_0:s27L4 s27d4_0:=s27g4 (s27h 13 3 [0x3ef1f6bba9958]) (by decide+kernel)
def s27d4_1:=s27s 9 [0x7b905ef222f08dc84b,0x86172134d1f2134614,0xbc3d7931f0a88f]
set_option maxHeartbeats 0 in
theorem s27l4_1:s27L4 s27d4_1:=s27g4 (s27h 1 12 [1]) (by decide+kernel)
def s27_d_4:=(s27d4_0 ++ s27d4_1)
theorem s27_l_4:s27L4 s27_d_4:=(LevelN_append s27l4_0 s27l4_1)
def s27_x_4:=toC16 s27_d_4
set_option maxHeartbeats 0 in
theorem s27_n_4:49=s27_d_4.length:=by decide+kernel
def s27_d_5:=s27s 28 [0x3f643f203d003d003f,0xfe00fc8cc7e7aa3f0c,0x1aa3f0bb1f8b78ff10,0xd1f821f8448fc53c7e,0xda3fa43f683f183f0d,0x1fa0178af8fc2347e2,0xc3f243fc82fc83f1f7,8]
set_option maxHeartbeats 0 in
theorem s27_l_5:LevelN true s27_T 5 s27_d_5:=levelStep_fast (nl:=49) (nx:=s27_x_4) (s27h 45 3 [0x81f2fb908d386c2640,0x298a7aa1a8e9019414,0x4a6e7c64]) s27_cfg s27_l_4 s27_n_4 rfl (by decide+kernel)
def s27_x_5:=toC16 s27_d_5
set_option maxHeartbeats 0 in
theorem s27_n_5:28=s27_d_5.length:=rfl
def s27_d_6:=s27s 1 [31]
set_option maxHeartbeats 0 in
theorem s27_l_6:LevelN true s27_T 6 s27_d_6:=levelStep_fast (nl:=28) (nx:=s27_x_5) (s27h 14 3 [0]) s27_cfg s27_l_5 s27_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T:Nat:=0x2ee02ee02ee02ee
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
def s28_Z:List SliceD:=[]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=fun _ h=>by cases h
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide+kernel)
def s28_PM:List Nat:=[2,4,8,32,64,0x80,0x200]
def s28_QM:List Nat:=[1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (_:Nat):Nat×Nat:=(65536,65536)
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [15]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 0 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T:Nat:=0xa32fa000a32fa
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xcccccccccccccccc,4,[0,2,4,3],false):=mkSlice (w:=2) s29_B s10_B s10_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0x3333333333333333,4,[0,2,3,4],false):=mkSlice (w:=0) s29_B s28_B s28_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,4,3],false),(0x3333333333333333,4,[0,2,3,4],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[1,3,4,5,6,7,9,12,13,17,19],[0,2,8,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x1000,0x2000,0x20000,0x80000]
def s29_QM:List Nat:=[1,4,0x100,0x400,0x800,0x4000,0x8000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 2 2 0x1fffff 11 21 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (_:Nat):Nat×Nat:=(65544,65544)
def s29s:=Packed.states g_in5 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_4:=s29s 2 [0x8cc7c7aa3e]
set_option maxHeartbeats 0 in
theorem s29_l_4:LevelN true s29_T 4 s29_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 2 [0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide+kernel)
def s29_x_4:=toC16 s29_d_4
set_option maxHeartbeats 0 in
theorem s29_n_4:2=s29_d_4.length:=rfl
def s29_d_5:=s29s 1 [31]
set_option maxHeartbeats 0 in
theorem s29_l_5:LevelN true s29_T 5 s29_d_5:=levelStep_fast (nl:=2) (nx:=s29_x_4) (s29h 1 2 [0]) s29_cfg s29_l_4 s29_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T:Nat:=0x2eeeee002eeeee
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,18,22),(3,17,25),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
def s30_Z:List SliceD:=[]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=fun _ h=>by cases h
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,21],[0,4,8,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide)) (by decide+kernel)
def s30_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def s30_QM:List Nat:=[1,16,0x100,0x1000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 0 0 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (_:Nat):Nat×Nat:=(65536,65536)
def s30s:=Packed.states g_in5 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_4:=s30s 1 [31]
set_option maxHeartbeats 0 in
theorem s30_l_4:LevelN true s30_T 4 s30_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 0 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T:Nat:=0x6aea6aea6aea6aea
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s31_B s3_B s3_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s31_s_0
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def s31_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x8000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (_:Nat):Nat×Nat:=(65536,65536)
def s31s:=Packed.states g_in4 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_4:=s31s 1 [15]
set_option maxHeartbeats 0 in
theorem s31_l_4:LevelN true s31_T 4 s31_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s31h 0 1 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T:Nat:=0x1ef01ef01ef01ef0
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s32_B s4_B s4_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[4,5,6,7,9,10,11,12],[0,1,2,3,8,13,14,15])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[16,32,64,0x80,0x200,0x400,0x800,0x1000]
def s32_QM:List Nat:=[1,2,4,8,0x100,0x2000,0x4000,0x8000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (_:Nat):Nat×Nat:=(65536,65536)
def s32s:=Packed.states g_in4 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_4:=s32s 1 [15]
set_option maxHeartbeats 0 in
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s32h 0 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T:Nat:=0x8780878087808780
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xff00ff00ff00ff00,4,[2,0,1],true):=mkSlice (w:=8) s33_B s3_B s3_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[2,0,1],true)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[0x80,0x100,0x200,0x400,0x8000]
def s33_QM:List Nat:=[1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (_:Nat):Nat×Nat:=(65536,65536)
def s33s:=Packed.states g_in4 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_4:=s33s 1 [15]
set_option maxHeartbeats 0 in
theorem s33_l_4:LevelN true s33_T 4 s33_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s33h 0 1 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T:Nat:=0x8380838083808380
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xff00ff00ff00ff00,4,[1,2,0],true):=mkSlice (w:=8) s34_B s14_B s14_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[1,2,0],true)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[0x80,0x100,0x200,0x8000]
def s34_QM:List Nat:=[1,2,4,8,16,32,64,0x400,0x800,0x1000,0x2000,0x4000]
def s34_C16:=toC16 s34_t.cuts
def s34_K16:=toC16 (s34_t.kws.map mkKwM)
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s34_PM s34_QM s34_C16 s34_K16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (_:Nat):Nat×Nat:=(65536,65536)
def s34s:=Packed.states g_in4 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_4:=s34s 1 [15]
set_option maxHeartbeats 0 in
theorem s34_l_4:LevelN true s34_T 4 s34_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s34h 0 1 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T:Nat:=0x2eee2eee2eee2eee
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s35_B s0_B s0_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s35_s_0
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s35_QM:List Nat:=[1,16,0x100,0x1000,0x4000,0x8000]
def s35_C16:=toC16 s35_t.cuts
def s35_K16:=toC16 (s35_t.kws.map mkKwM)
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s35_PM s35_QM s35_C16 s35_K16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (_:Nat):Nat×Nat:=(65536,65536)
def s35s:=Packed.states g_in4 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_3:=s35s 1 [15]
set_option maxHeartbeats 0 in
theorem s35_l_3:LevelN true s35_T 3 s35_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s35h 0 1 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def stop_T:Nat:=0x838b838093df3300
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,20,21),(1,8,10),(2,17,21),(3,0,8),(4,0,16),(5,7,39)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xa0000000a000,3,[1,5],true):=mkSlice (w:=13) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0xf0000000,3,[0,1],true):=mkSlice (w:=28) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0xaa00000000000000,3,[1,2],true):=mkSlice (w:=57) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0xa000a000,3,[1,4],true):=mkSlice (w:=13) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0xf0000000f000,4,[1,5,0],true):=mkSlice (w:=12) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xa0a00000a0a0,4,[1,5,3],false):=mkSlice (w:=5) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xaaaa000000000000,4,[3,2,1],true):=mkSlice (w:=49) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xff0000000000,4,[1,2,0],true):=mkSlice (w:=40) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xf000f000f000f000,6,[5,4,1,0],true):=mkSlice (w:=12) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0xa000a000a000a000,4,[4,5,1],true):=mkSlice (w:=13) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0x5555555555555555,6,[4,2,3,5,1],false):=mkSlice (w:=0) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xaaaa00000000,4,[1,2,3],false):=mkSlice (w:=33) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0xcccccccccccccccc,7,[0,2,4,5,3],false):=mkSlice (w:=2) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xaaaaaaaa,7,[4,2,1,3],false):=mkSlice (w:=1) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xff000000ff000000,6,[5,1,2,0],true):=mkSlice (w:=24) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xaaaa0000aaaa,5,[2,5,1,3],false):=mkSlice (w:=1) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xaa0000000000,3,[1,2],true):=mkSlice (w:=41) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xff00000000000000,4,[1,2,0],true):=mkSlice (w:=56) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0x505050505050505,4,[4,3,5,1],false):=mkSlice (w:=0) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xff000000ff0000,5,[2,5,1,0],true):=mkSlice (w:=16) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0xaa00aa00,4,[1,2,4],true):=mkSlice (w:=9) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0x2222222222222222,4,[3,4,5,2],false):=mkSlice (w:=1) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[1,2,4,3],false):=mkSlice (w:=33) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xaa000000aa00,4,[1,2,5],true):=mkSlice (w:=9) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xff00ff00000000,5,[0,1,4,2],false):=mkSlice (w:=32) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0x30303030,3,[3,4,0],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xc000c000c000c0,3,[0,4,5],false):=mkSlice (w:=6) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0x22222222,3,[3,4,2],false):=mkSlice (w:=1) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0x3030303030303030,4,[3,4,0,5],false):=mkSlice (w:=4) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,5,[4,5,1,2],true):=mkSlice (w:=9) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xffff00000000,5,[0,1,2,3],false):=mkSlice (w:=32) stop_B s34_B s34_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xf0f0f0f0,7,[4,0,1,3],false):=mkSlice (w:=4) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0x5050505,3,[4,3,1],false):=mkSlice (w:=0) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xaa000000,3,[1,2],true):=mkSlice (w:=25) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0xa0a0a0a00000000,3,[4,3,1],false):=mkSlice (w:=33) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xf000f000,4,[1,0,4],true):=mkSlice (w:=12) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xaaaa0000,4,[3,2,1],true):=mkSlice (w:=17) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xff000000,4,[1,0,2],true):=mkSlice (w:=24) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xf0000000f0000000,4,[5,0,1],true):=mkSlice (w:=28) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0xff000000ff00,5,[1,2,5,0],true):=mkSlice (w:=8) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0xa0a0a0a0,4,[1,4,3],false):=mkSlice (w:=5) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0xf0f00000,4,[3,0,1],true):=mkSlice (w:=20) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[0,1,4,2,5],false):=mkSlice (w:=0) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xf0f0f0f00000000,4,[4,0,3,1],false):=mkSlice (w:=32) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[3,5,2,0,1],true):=mkSlice (w:=16) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0x33333333,4,[3,4,0,2],false):=mkSlice (w:=0) stop_B s35_B s35_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[2,1,4,5,3],false):=mkSlice (w:=1) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0xf0f00000f0f00000,5,[5,3,0,1],true):=mkSlice (w:=20) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0x3333333333333333,5,[3,4,0,5,2],false):=mkSlice (w:=0) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0xf000f000f000f0,5,[1,0,4,5],false):=mkSlice (w:=4) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,4,[0,4,5,3],false):=mkSlice (w:=6) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0xffff0000,5,[3,0,2,1],true):=mkSlice (w:=16) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0xcc00cc00cc00cc,4,[0,4,2,5],false):=mkSlice (w:=2) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0xffffffff00000000,8,[0,1,2,4,3],false):=mkSlice (w:=32) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[0,1,4,3,5],false):=mkSlice (w:=4) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0xff000000000000,3,[2,1,0],true):=mkSlice (w:=48) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0x50505050,3,[4,3,1],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0x5050505050505050,4,[4,3,1,5],false):=mkSlice (w:=4) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58:SliceProp true stop_R stop_T (0xf0000000f00000,3,[5,0,1],true):=mkSlice (w:=20) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59:SliceProp true stop_R stop_T (0xaa00aa00000000,3,[1,4,2],false):=mkSlice (w:=33) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,4,[1,4,5,2],false):=mkSlice (w:=1) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61:SliceProp true stop_R stop_T (0xa0a0a0a,3,[4,3,1],false):=mkSlice (w:=1) stop_B s0_B s0_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xa0000000a000,3,[1,5],true),(0xf0000000,3,[0,1],true),(0xaa00000000000000,3,[1,2],true),(0xa000a000,3,[1,4],true),(0xf0000000f000,4,[1,5,0],true),(0xa0a00000a0a0,4,[1,5,3],false),(0xaaaa000000000000,4,[3,2,1],true),(0xff0000000000,4,[1,2,0],true),(0xf000f000f000f000,6,[5,4,1,0],true),(0xa000a000a000a000,4,[4,5,1],true),(0x5555555555555555,6,[4,2,3,5,1],false),(0xaaaa00000000,4,[1,2,3],false),(0xcccccccccccccccc,7,[0,2,4,5,3],false),(0xaaaaaaaa,7,[4,2,1,3],false),(0xff000000ff000000,6,[5,1,2,0],true),(0xaaaa0000aaaa,5,[2,5,1,3],false),(0xaa0000000000,3,[1,2],true),(0xff00000000000000,4,[1,2,0],true),(0x505050505050505,4,[4,3,5,1],false),(0xff000000ff0000,5,[2,5,1,0],true),(0xaa00aa00,4,[1,2,4],true),(0x2222222222222222,4,[3,4,5,2],false),(0xaaaaaaaa00000000,6,[1,2,4,3],false),(0xaa000000aa00,4,[1,2,5],true),(0xff00ff00000000,5,[0,1,4,2],false),(0x30303030,3,[3,4,0],false),(0xc000c000c000c0,3,[0,4,5],false),(0x22222222,3,[3,4,2],false),(0x3030303030303030,4,[3,4,0,5],false),(0xaa00aa00aa00aa00,5,[4,5,1,2],true),(0xffff00000000,5,[0,1,2,3],false),(0xf0f0f0f0,7,[4,0,1,3],false),(0x5050505,3,[4,3,1],false),(0xaa000000,3,[1,2],true),(0xa0a0a0a00000000,3,[4,3,1],false),(0xf000f000,4,[1,0,4],true),(0xaaaa0000,4,[3,2,1],true),(0xff000000,4,[1,0,2],true),(0xf0000000f0000000,4,[5,0,1],true),(0xff000000ff00,5,[1,2,5,0],true),(0xa0a0a0a0,4,[1,4,3],false),(0xf0f00000,4,[3,0,1],true),(0xff00ff00ff00ff,8,[0,1,4,2,5],false),(0xf0f0f0f00000000,4,[4,0,3,1],false),(0xffff0000ffff0000,8,[3,5,2,0,1],true),(0x33333333,4,[3,4,0,2],false),(0xaaaaaaaaaaaaaaaa,8,[2,1,4,5,3],false),(0xf0f00000f0f00000,5,[5,3,0,1],true),(0x3333333333333333,5,[3,4,0,5,2],false),(0xf000f000f000f0,5,[1,0,4,5],false),(0xc0c0c0c0c0c0c0c0,4,[0,4,5,3],false),(0xffff0000,5,[3,0,2,1],true),(0xcc00cc00cc00cc,4,[0,4,2,5],false),(0xffffffff00000000,8,[0,1,2,4,3],false),(0xf0f0f0f0f0f0f0f0,9,[0,1,4,3,5],false),(0xff000000000000,3,[2,1,0],true),(0x50505050,3,[4,3,1],false),(0x5050505050505050,4,[4,3,1,5],false),(0xf0000000f00000,3,[5,0,1],true),(0xaa00aa00000000,3,[1,4,2],false),(0xaa00aa00aa00aa,4,[1,4,5,2],false),(0xa0a0a0a,3,[4,3,1],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact stop_s_0
 · exact stop_s_1
 · exact stop_s_2
 · exact stop_s_3
 · exact stop_s_4
 · exact stop_s_5
 · exact stop_s_6
 · exact stop_s_7
 · exact stop_s_8
 · exact stop_s_9
 · exact stop_s_10
 · exact stop_s_11
 · exact stop_s_12
 · exact stop_s_13
 · exact stop_s_14
 · exact stop_s_15
 · exact stop_s_16
 · exact stop_s_17
 · exact stop_s_18
 · exact stop_s_19
 · exact stop_s_20
 · exact stop_s_21
 · exact stop_s_22
 · exact stop_s_23
 · exact stop_s_24
 · exact stop_s_25
 · exact stop_s_26
 · exact stop_s_27
 · exact stop_s_28
 · exact stop_s_29
 · exact stop_s_30
 · exact stop_s_31
 · exact stop_s_32
 · exact stop_s_33
 · exact stop_s_34
 · exact stop_s_35
 · exact stop_s_36
 · exact stop_s_37
 · exact stop_s_38
 · exact stop_s_39
 · exact stop_s_40
 · exact stop_s_41
 · exact stop_s_42
 · exact stop_s_43
 · exact stop_s_44
 · exact stop_s_45
 · exact stop_s_46
 · exact stop_s_47
 · exact stop_s_48
 · exact stop_s_49
 · exact stop_s_50
 · exact stop_s_51
 · exact stop_s_52
 · exact stop_s_53
 · exact stop_s_54
 · exact stop_s_55
 · exact stop_s_56
 · exact stop_s_57
 · exact stop_s_58
 · exact stop_s_59
 · exact stop_s_60
 · exact stop_s_61
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(13,[(0,2,3)]),(35,[]),(36,[]),(37,[]),(38,[]),(13,[(3,2,3)]),(39,[]),(40,[]),(41,[]),(13,[(2,1,2)]),(42,[]),(43,[]),(44,[(0,3,4)]),(45,[]),(13,[(0,0,2)]),(12,[(0,0,1)]),(31,[(0,2,3)]),(46,[(0,0,1)]),(47,[]),(44,[]),(13,[(0,1,2)]),(48,[]),(44,[(0,2,4)]),(49,[]),(46,[(2,0,1)]),(31,[(2,0,2)]),(50,[]),(13,[(2,0,2)]),(31,[(3,2,3)]),(31,[(0,0,2)]),(31,[(0,1,2)]),(51,[]),(42,[(0,0,1)]),(52,[]),(53,[]),(54,[(0,0,1)]),(12,[(2,2,4)]),(44,[(2,2,4)]),(42,[(0,1,3)]),(44,[(2,3,4)]),(31,[(0,0,1)]),(44,[(0,2,3)]),(54,[(2,0,1)]),(31,[(2,1,2)]),(53,[(0,1,2)]),(42,[(3,1,3)]),(42,[(0,0,3)]),(12,[(1,2,4)]),(42,[(2,0,1)]),(24,[(0,0,1)]),(12,[(0,0,2)]),(54,[(0,1,2)]),(54,[(0,0,2)]),(55,[]),(13,[(0,0,1)]),(53,[(3,1,2)]),(42,[(0,0,2)]),(56,[]),(54,[(0,1,3)]),(12,[(0,1,3)]),(12,[(3,0,1)]),(42,[(0,1,2)]),(54,[(3,0,1)]),(12,[(0,1,2)]),(42,[(3,1,2)]),(57,[]),(53,[(2,3,4)]),(12,[(3,0,2)]),(58,[]),(12,[(0,2,4)]),(42,[(0,2,3)]),(42,[(0,3,4)]),(54,[(0,0,2),(0,0,1)]),(42,[(3,0,3)]),(44,[(0,3,4),(3,5,2)]),(54,[(3,1,3)]),(54,[(0,0,2),(3,5,1)]),(31,[(2,0,2),(3,4,3)]),(44,[(0,0,4)]),(54,[(3,1,2)]),(54,[(2,1,2)]),(44,[(0,2,3),(0,5,4)]),(54,[(2,0,1),(0,0,1)]),(54,[(1,1,2)]),(10,[(2,0,2)]),(54,[(0,0,1),(3,5,3)]),(54,[]),(54,[(3,0,2),(0,0,1)]),(42,[(3,0,1)]),(53,[(0,0,1)]),(13,[(2,0,2),(3,4,3)]),(54,[(3,1,3),(0,0,1)]),(59,[]),(54,[(3,0,2)]),(54,[(3,0,2),(3,5,1)]),(42,[(3,0,2)]),(12,[(1,0,3)]),(12,[(2,0,3)]),(53,[(1,3,4)]),(42,[(0,1,4)]),(54,[(0,1,3),(3,5,0)]),(54,[(1,1,2),(0,5,0)]),(54,[(3,1,3),(3,5,0)]),(42,[(3,0,1),(3,5,3)]),(12,[(2,2,3)]),(44,[(2,1,3)]),(54,[(1,0,1)]),(42,[(0,0,1),(0,5,3)]),(42,[(3,0,4)]),(54,[(0,0,3)]),(60,[]),(54,[(2,0,2)]),(42,[(0,0,4)]),(22,[(2,0,1)]),(54,[(0,0,1),(1,5,3)]),(42,[(3,0,3),(3,5,1)]),(12,[(1,2,3)]),(12,[(2,1,2)]),(54,[(3,0,3),(3,5,1)]),(54,[(0,1,3),(2,0,1)]),(12,[(3,0,3)]),(44,[(2,2,4),(3,5,3)]),(44,[(2,3,4),(3,5,2)]),(54,[(0,0,1),(1,1,2)]),(10,[(1,0,2)]),(54,[(0,0,1),(1,5,2)]),(44,[(1,1,3)]),(54,[(1,0,2)]),(42,[(0,0,1),(3,5,3)]),(54,[(0,2,3)]),(13,[(0,1,2),(3,4,3)]),(44,[(0,3,4),(0,0,4)]),(12,[(1,0,3),(0,5,1)]),(42,[(0,2,4)]),(12,[(2,0,2)]),(44,[(0,2,4),(3,5,3)]),(42,[(1,0,1)]),(12,[(1,0,2)]),(54,[(3,0,3)]),(44,[(2,2,4),(0,2,4)]),(22,[(1,0,1)]),(44,[(2,3,4),(0,3,4)]),(19,[(2,1,3)]),(12,[(0,0,3)]),(42,[(0,0,1),(0,0,2)]),(42,[(0,3,4),(3,5,2)]),(54,[(0,0,1),(0,1,3)]),(42,[(3,1,4)]),(31,[(2,0,1)]),(53,[(3,1,2),(3,5,0)]),(42,[(0,3,4),(3,5,1)]),(12,[(2,0,1)]),(12,[(2,0,4)]),(54,[(0,0,2),(1,5,4)]),(44,[(2,2,4),(0,2,3)]),(54,[(0,0,2),(1,5,1)]),(44,[(0,3,4),(1,1,3)]),(54,[(2,1,2),(3,5,0)]),(12,[(0,0,2),(1,5,3)]),(54,[(3,2,3)]),(54,[(2,0,1),(3,0,1)]),(54,[(2,1,2),(2,0,1)]),(12,[(1,2,3),(0,5,1)]),(12,[(2,1,3)]),(53,[(2,3,4),(0,0,1)]),(12,[(1,3,4)]),(54,[(1,0,2),(0,5,1)]),(42,[(0,0,1),(3,5,2)]),(42,[(0,0,2),(0,5,3)]),(12,[(0,2,3)]),(44,[(0,3,4),(0,2,3)]),(42,[(3,0,2),(3,5,1)]),(42,[(0,0,2),(3,5,4)]),(54,[(2,1,2),(3,5,3)]),(53,[(0,0,1),(1,3,4)]),(44,[(0,2,3),(2,5,4)]),(13,[(0,0,1),(3,4,3)]),(12,[(0,1,3),(3,5,2)]),(19,[(2,0,2)]),(12,[(1,0,4)]),(42,[(3,0,4),(3,5,1)]),(54,[(1,0,1),(0,0,1)]),(42,[(0,0,2),(1,5,4)]),(44,[(0,2,3),(3,5,4)]),(54,[(3,0,2),(1,5,1)]),(42,[(3,1,3),(3,5,0)]),(44,[(0,2,4),(0,0,4)]),(42,[(3,0,2),(0,0,1)]),(54,[(0,0,1),(1,0,1),(3,5,6)]),(31,[(0,0,1),(3,4,3)]),(42,[(3,1,3),(0,0,3)]),(42,[(0,1,2),(3,5,3)]),(54,[(0,1,2),(1,1,2),(3,5,6)]),(42,[(0,0,3),(3,5,2)]),(54,[(3,0,3),(1,5,1)]),(42,[(0,0,1),(0,0,3)]),(12,[(0,0,2),(1,5,3),(3,4,2)]),(54,[(0,0,1),(0,0,2),(1,6,4)]),(12,[(2,2,4),(0,0,2)]),(53,[(0,0,1),(0,5,2)]),(54,[(2,0,1),(1,5,2)]),(42,[(3,1,4),(3,5,0)]),(54,[(3,0,3),(3,5,2)]),(42,[(0,0,3),(3,5,1)]),(42,[(3,0,2),(3,5,3)]),(31,[(0,0,1),(1,4,2)]),(12,[(0,0,1),(0,0,2)]),(54,[(3,1,2),(3,5,3)]),(53,[(3,2,4)]),(42,[(0,1,2),(0,5,3)]),(42,[(3,0,3),(0,0,1)]),(12,[(2,3,4)]),(44,[(0,0,4),(1,1,3)]),(61,[]),(44,[(2,2,4),(3,5,0)]),(31,[(0,1,2),(3,4,0)]),(53,[(1,2,3)]),(13,[(0,0,1),(1,4,2)]),(42,[(0,0,1),(0,5,2)]),(12,[(3,0,3),(3,5,2)]),(42,[(3,0,3),(3,5,2)]),(44,[(2,3,4),(0,0,4)]),(31,[(0,0,1),(3,4,2)]),(42,[(3,0,3),(1,5,1)]),(54,[(1,1,2),(2,5,0)]),(31,[(2,1,2),(3,4,0)]),(42,[(3,0,4),(3,5,2)]),(44,[(2,3,4),(3,5,0)]),(42,[(0,0,2),(3,5,1)]),(13,[(2,0,1)]),(44,[(0,2,3),(0,0,4)]),(54,[(3,0,3),(1,5,2)]),(53,[(1,1,2)]),(12,[(1,2,3),(0,5,0)]),(44,[(2,1,3),(0,0,4)]),(42,[(0,0,2),(3,5,3)]),(42,[(0,0,3),(0,0,2)]),(54,[(1,0,2),(2,5,1)]),(42,[(3,1,4),(1,5,0)]),(44,[(2,2,4),(0,0,4)]),(42,[(0,0,3),(3,0,2)]),(54,[(2,1,2),(3,1,2)]),(12,[(0,0,2),(3,5,3)]),(42,[(3,0,3),(0,0,2)]),(42,[(0,2,3),(0,3,4)]),(42,[(3,0,4),(0,0,2)]),(42,[(3,0,1),(3,5,3),(0,0,2)]),(42,[(3,1,2),(0,0,1)]),(12,[(2,0,4),(0,0,1)]),(12,[(3,0,2),(3,5,1)]),(42,[(0,0,2),(0,0,4)]),(12,[(3,0,2),(0,0,1)]),(31,[(0,1,2),(3,4,3)]),(12,[(2,2,3),(2,2,4)]),(42,[(0,1,2),(3,5,0)]),(42,[(3,0,1),(3,5,2)]),(12,[(1,2,3),(2,5,0)]),(42,[(0,1,4),(3,5,2)]),(42,[(3,0,3),(3,5,1),(0,0,2)]),(53,[(2,1,2)]),(53,[(3,1,2),(0,0,1)]),(12,[(0,0,1),(2,2,4)]),(53,[(0,0,1),(3,5,2)]),(44,[(0,2,3),(1,5,4)]),(44,[(3,3,1),(0,4,0),(1,5,6)]),(44,[(0,2,4),(1,1,3)]),(44,[(2,2,4),(1,1,3)]),(49,[(0,0,1)]),(42,[(3,0,1),(0,0,2)]),(12,[(1,3,4),(2,5,0)]),(53,[(2,3,4),(0,1,2)]),(13,[(0,0,1),(3,4,2)]),(53,[(2,3,4),(3,1,2)]),(12,[(0,0,1),(1,5,4)]),(54,[(0,1,2),(1,1,2)]),(54,[(0,0,1),(3,0,2),(1,6,5)]),(42,[(0,0,1),(0,1,2)]),(53,[(1,3,4),(3,1,2)]),(53,[(0,0,1),(0,1,2)]),(12,[(3,4,2),(1,2,3),(0,0,6)]),(53,[(1,3,4),(0,1,2)]),(42,[(0,0,3),(3,0,1)]),(53,[(1,1,2),(0,5,0)]),(12,[(2,0,2),(2,2,4)]),(44,[(0,3,4),(1,3,1),(0,4,0)]),(12,[(3,4,2),(1,2,3),(0,1,6)]),(44,[(1,3,1),(3,4,2),(3,6,3)]),(12,[(0,1,2),(2,2,4)]),(12,[(0,1,3),(1,5,4)]),(53,[(0,0,1),(1,1,2)]),(42,[(3,1,2),(3,5,0)]),(42,[(0,0,1),(3,5,4)]),(44,[(0,2,3),(3,5,0)]),(13,[(0,1,2),(3,4,0)]),(12,[(3,0,3),(1,5,4)]),(53,[(3,2,3)]),(53,[(3,1,2),(3,5,0),(3,4,3)]),(12,[(2,2,4),(1,2,3)]),(12,[(1,0,2),(0,5,1)]),(53,[(3,1,2),(3,5,0),(1,4,3)]),(42,[(0,0,1),(0,5,4)]),(12,[(2,1,2),(1,5,4)]),(12,[(0,0,1),(0,0,2),(3,6,3)]),(12,[(1,2,3),(2,5,4)]),(12,[(2,1,2),(2,2,4)]),(42,[(0,0,1),(0,1,4)]),(12,[(2,0,2),(1,5,4)]),(12,[(0,0,1),(0,0,2),(3,4,2)]),(54,[(0,0,1),(3,5,3),(3,0,2)]),(42,[(3,1,4),(0,0,1)]),(42,[(0,1,4),(3,5,0)]),(12,[(0,0,1),(1,0,4)]),(44,[(0,4,0),(0,3,2),(1,6,5)]),(42,[(2,0,1),(0,0,4)]),(12,[(0,0,1),(3,5,4)]),(53,[(0,1,2),(1,1,2)]),(53,[(0,1,2),(1,1,2),(3,5,6)]),(53,[(2,1,2),(0,0,1)]),(53,[(2,1,2),(3,1,2)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[8,9,12,13,16,17,18,19,20,22,23,24,25,28,31,39,40,41,47,48,49,51,55,56,57,63],[0,1,2,3,4,5,6,7,10,11,14,15,21,26,27,29,30,32,33,34,35,36,37,38,42,43,44,45,46,50,52,53,54,58,59,60,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x10000000,0x80000000,0x8000000000,0x10000000000,0x20000000000,0x800000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x400,0x800,0x4000,0x8000,0x200000,0x4000000,0x8000000,0x20000000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 354 354 0x3fffffffff 26 38 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (65540,12) else (65538,12)) else (174,11)) else (bif bt v 10 then (111,11) else (108,11))) else (bif bt v 9 then (bif bt v 10 then (105,11) else (104,11)) else (bif bt v 10 then (101,11) else (98,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (96,11) else (89,11)) else (65539,10)) else (bif bt v 9 then (142,10) else (119,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (116,10) else (113,10)) else (bif bt v 9 then (102,10) else (100,10))) else (bif bt v 8 then (bif bt v 9 then (99,10) else (94,10)) else (bif bt v 9 then (91,10) else (90,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (87,10) else (86,10)) else (bif bt v 9 then (81,10) else (80,10))) else (bif bt v 8 then (bif bt v 9 then (79,10) else (78,10)) else (bif bt v 9 then (75,10) else (53,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (41,10) else (38,10)) else (95,9)) else (bif bt v 8 then (85,9) else (83,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (82,9) else (77,9)) else (bif bt v 8 then (76,9) else (74,9))) else (bif bt v 7 then (bif bt v 8 then (73,9) else (72,9)) else (bif bt v 8 then (70,9) else (69,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (65,9) else (64,9)) else (bif bt v 8 then (63,9) else (62,9))) else (bif bt v 7 then (bif bt v 8 then (60,9) else (51,9)) else (bif bt v 8 then (49,9) else (44,9)))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (43,9) else (36,9)) else (bif bt v 8 then (33,9) else (23,9))) else (bif bt v 7 then (bif bt v 8 then (17,9) else (15,9)) else (bif bt v 8 then (4,9) else (1,9)))) else (bif bt v 6 then (bif bt v 7 then (84,8) else (71,8)) else (bif bt v 7 then (68,8) else (67,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (59,8) else (58,8)) else (bif bt v 7 then (57,8) else (55,8))) else (bif bt v 6 then (bif bt v 7 then (54,8) else (52,8)) else (bif bt v 7 then (50,8) else (48,8)))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (47,8) else (42,8)) else (bif bt v 7 then (40,8) else (39,8))) else (bif bt v 6 then (bif bt v 7 then (37,8) else (35,8)) else (bif bt v 7 then (16,8) else (9,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (7,8) else (5,8)) else (61,7)) else (bif bt v 6 then (56,7) else (46,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (45,7) else (34,7)) else (bif bt v 6 then (32,7) else (31,7))) else (bif bt v 5 then (bif bt v 6 then (30,7) else (27,7)) else (bif bt v 6 then (26,7) else (25,7)))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (20,7) else (11,7)) else (bif bt v 6 then (6,7) else (3,7))) else (bif bt v 5 then (bif bt v 6 then (2,7) else (0,7)) else (28,6))) else (bif bt v 4 then (bif bt v 5 then (24,6) else (22,6)) else (bif bt v 5 then (21,6) else (19,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (14,6) else (13,6)) else (65544,5)) else (bif bt v 4 then (65542,5) else (65541,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (18,5) else (12,5)) else (bif bt v 4 then (10,5) else (8,5))) else (bif bt v 3 then (65543,4) else (65537,4))) else (65536,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 354 354 0 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms [] Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=0) (nx:=[]) hs stop_cfg (LevelN_nil true stop_T 4) rfl rfl h
def stopd5_0:=stops 40 [0x4184166c730828d8e6,0xc14a01b1cc6001ee8a,0xe63001b18e1ea01b1c,0x18c0800d906001a2d8,0x6300044c520c600363,0x8c006c29063022628c,0x31c00d8f2100343641,0xd9e4d71471875806c7,0x8734f27821b1c4f2a3,0x33608911864d8c678d,0xcd8e61019b11ca4420,0x361cd3d04666c7208c,0x6d4607e437c4724633,0x7c47226f44837c4722,0x24de8906f887973683,0x8831804d8c70df10f3,0x73048644418c120c38,0x611c9364e630d88e4c,0x539c0ab487188e4d8e,0x66d3cea6e94ef369b6,0x4df3c24]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 7 354 [0xd7d7f5107ffd7f51d7]) (by decide+kernel)
def stopd5_1:=stops 30 [0xf5710a3c30e2a77112,0x508f7ab8246851e187,0x9dc408f0db8508a9dc,0x60a398d25312e7bd0a,0x5a431cf1698a38cb4e,0xae0ab2d548638e785,0x53982acd2d21c6f3e9,0x14ef4290ae18b18915,0x6e4e34e115529d3852,0xca72710ab29c62c7ec,0x54847bd1a429c2acb5,0x717a729cb64b5c8f7a,0x4e37ab29dea4b5ca72,0x734d7ad29c9c48eca7,0xab4e57af29cd34d3ca,0x21cf7c]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 2 354 [0x145]) (by decide+kernel)
def stop_d_5:=(stopd5_0 ++ stopd5_1)
theorem stop_l_5:stopL5 stop_d_5:=(LevelN_append stopl5_0 stopl5_1)
def stop_x_5:=toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:70=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 354 354 70 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=70) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0xf54ac58fa091a858fa,0x525550364bea822a5,0xb328be115945f1e004,0x831ce003c831fa16c1,0x92d845c0603db0742d,0x4e72dce00c0796011,0x16f80364b71fdc05b8,0x3d2c5d96d962ec7ff0,0xe76142c79d02858f32,0x8799a8962eca160d33,0x34cf5273c05b863e00,0x396e9d22c780e72980,0x414089511ee02dca27,0xd1285f082810525448,0x5070a49890c1051261,0xdc613996e37650be10,0x658be23d7b12dca362,0x87c58524c9d]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 8 354 [0xbf95adae0fafe]) (by decide+kernel)
def stopd6_1:=stops 40 [0x58f84fa0c22658fa,0x8060059321fd0c58fa,0x750c58fad8180164ca,0x5834d380c16e58fa2,0xc2ae9c061152c7d060,0xdd3e8306c963e83002,0x1643830ff963e80162,0x63b8c002c290e30480,0xf6a58be7b31dc405b9,0x6f041862c79bdb8de,0xc95182c10a6f07796d,0x5f0210585254481082,0xa49890c1059261d12c,0x4b17c37658be105870,0x5f166c5b8cf962ec80,0x63012230022c1b2162,0x827700671809100290,0x2e01f0a499f74147b1,0xa229260f500f8524c2,0x6003e688b007c1]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 5 355 [0x4debafe5e]) (by decide+kernel)
def stopd6_2:=stops 40 [0x1f0a418c007c2916,0xbe147b08007ba29263,0xa4c89e4e007c9908c,0x91875807c29263801f,0x5796fbdc95e7803e14,0xf42f8b7c715ef765be,0xc4f6932768800771a9,0x9c00790e9f42d84001,0x3f3800f223fe85b0e9,0xc2aa771208c1001262,0x27797c5c7d0be2e1a,0xbe0e7e85f05bf42f8,0x47c12f9effa17cf7bd,0x17dd1f0cbee89de5f7,0x7708b800b73b9f140,0x1018600112a1170e70,0x278802f86dc3000895,0x70a49890c0a50093,0xcc017c0090fd1ec14a,0x7807a3a93]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 13 356 [0x96b97d4bfeb8045d72,0x3dbdd700]) (by decide+kernel)
def stopd6_3:=stops 40 [0xc22a10fa0c16e10fa,0x5ba10fa0c1b210fa,0xd0600d8f618182dcf6,0xf4f8e00be0c16e7c67,0xa0d97c92f8308a9f29,0x99f2c017c183649f4f,0x50038524c48607a804,0x9c01dc1ea002dcee0f,0x363d8605bc03d83d43,0xe1483982430020e020,0x1b1ce30405b9ce6000,0x149312180034526100,0xc603f460045800688e,0x1fa00520c609fc01b,0x820028c1be20f9cda3,0x8718100070a518c121,0x7180400521c6090200,0x180010521c60900088,0x6090c0083180017a67,0x18c08993c6000899bc,0xc1200d106312000a4]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 24 357 [0xff5c024bf90055c029,0x5547fff5c0254c81a1,0x6beb8044245552]) (by decide+kernel)
def stopd6_4:=stops 40 [0xc001c2916301e600ce,0x18a000d6300070a418,0x70c00145338c6c006b,0x70c05680378c083803,0x78c00093378c056803,0x21c63700378c073803,0x80e300290e301ce005,0x1003428c6370014871,0xe930801a070a51890c,0x304003554986080016,0x80022629261001b1cc,0xb768930811314730,0x42dcbe1001b0a49840,0xc1801320e71192f846,0xd630024ce80363d891,0x149913c9c003932241,0xf20eb0038524c7000e,0x790419c00796a3800,0x1c01f0736003ca81c0,0xd4017c702b401f0704,0x3e92053e13]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 43 365 [0xeba3373661d725b19b,0xa175c025afaeba3afa,0xd750b064377b0e04c8,0xe64510845209840281,0xdae0110eb804b5c02a,3]) (by decide+kernel)
def stopd6_5:=stops 40 [0x380081cf22e53800f2,0x389ee00f83801f34fa,0x389f600fa389f200f8,0xd49fa7001d4713ecba,0xf0a027001f09fe7001,0xe4a067001e47001f59,0x747002839f47002829,0x73e8e27a803e8e2839,0x699f072f003e0e000b,0x5b9dc7039c01f47000,0x7b075873803b83ac00,0x6c738c3ed2dc03670,0x65093d80361cd3d900,0x38524c01b2839c03,0x70a48e6001c2926147,0x200dea0a1600e63c00,0x2f84f400499bc27a1e,0x14759e3ef1475a8680,0x48cf0508014951e27d,0x1f886c97c7801408a]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 18 357 [0xfad72ca8b5cbdad7d7,0x45175cbfad72feb5cb,0x35c17135c]) (by decide+kernel)
def stopd6_6:=stops 40 [0xb0d97d12f8365f3cbe,0xfa27d2452ec684fbcb,0x1dcf26b97634214200,0x304861041df546f7d3,0x3c7e628eb3ca1e28eb,0xaafae5f1e205022923,0x23cfb25d8eaa8897c3,0x444863c10913c1180f,0x9063bc94793c103852,0x3cc6f5e4a3e9e60947,0x1d72e9e362cc6f5e60,0xc1218c9061256c53bc,0x864d8e630c870a418,0x901940875b26c39a7b,0xca26fb65f0db940875,0xdd8101027d0dd84097,0x12a9810210fa515085,0x6dc344089510186881,0xc4863b279852b629c]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 36 370 [0x9175ae21d7ed166012,0x25e00da89598d988a2,0xd790804f6a23d6b5c4,0x4bf344201da4133e85,0x1d211d]) (by decide+kernel)
def stopd6_7:=stops 40 [0x1710da0da0c10b9cfa,0xc880c8d180c10a111a,0x304588fd43043e8c0f,0x621d10c10fa2418620,0x3761821f4486080c11,0xa3f70c10fa1019b1cc,0x96ea2e18be2010c10f,0xb70c12e6ae7b04bbee,0xc9e619b0e69ecd9f7c,0xca325f1fc8fe19b11,0x34857a47e12bcb4c7f,0xb0c90e70c31290ee7e,0x2331748a499f94770a,0x24848608cc933f38de,0x482330e14931218233,0x8b7186b25b88cc3852,0xccd8b51998d64f5ccd,0x4b71101b1cc1ead8a7,0x400973573d825dfa]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 23 374 [0x3f50c4ac485db2f31,0x908403522212a71214,0x1090513a29110]) (by decide+kernel)
def stopd6_8:=stops 40 [0x5f01b0e69ecd9facb7,0x4877247ef2bdfb521,0xfe237855c048738c4c,0xa8de17e256573f98de,0xd1bd475215ea3637bf,0x1c345b14e9146caf51,0x6837c472368c1758a3,0x5c26d4687e437c45c4,0xe837c45c26f44837c4,0xf9101427d06f881233,0xdf102468d1810d8c71,0x885981f9101428d180,0x839804105216609020,0x3982430120e6015a14,0xc6030e21bc6010e148,0x622041487182510221,0x67182510ce303221bc,0xe6090618441cc4414,0x8873012e4b98243022,0x30d]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 46 378 [0x9377524e8944dffc52,0x3d1075fa2412209104,0xf8804883aa7fa25a29,0x74de20169128110093,0x5153460d1374011093,0x824e51989c89117495,0x61d7]) (by decide+kernel)
def stopd6_9:=stops 40 [0x3982091467186c28c7,0x6c736809725c4686c6,0x498908e448e9305188,0x121823924c2391768a,0x61171b1cc2390e1493,0x7c0843639c414b4292,0x7c4830c444498fd621,0xbe243044449874621,0xfb8ee21b11c9ce3771,0x96e40310be3f7885f3,0x690e720b6c5384bbfc,0xd96e1067021e615614,0xecd8b73812e5984bbf,0xad9ebd9b16a30d6cb7,0x83adb14e71b167d861,0xa0ab487393c9c0b53c,0x156ffe90af48ffa57b,0x11dc20ce0c69e6712,8]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 38 365 [0xbca4568914a216893a,0x5f5c18435c184352d4,0x61445ab5c18501853,0x2d0304030260418035,0x520c182ee030620f44,0x3060c302c30618d]) (by decide+kernel)
def stopd6_10:=stops 40 [0x2565d1c2ef2ea00c6f,0xe8e28fc43ea0147b38,0x25d1c35d2e9484e443,0x1c770ab48e0e73841,0xea48e6be5bf24d92de,0x746f4db1bf91238699,0xc53f26c5b8c35f2dd3,0xf141936507309e1736,0xcda02cb70978092dc,0xe7ae0e1481ccb83852,0x4873a480f2be035215,0x11a4df3c1426d055dc,0x437048d1a3c30e1437,0x10a3c1422a771123c1,0xa1b81ee6d1e0a1f57,0xc72d68f33c3b770d3,0xe5c058f30d7c058f3,0x5be02492d831c924b6,0x3fbc0]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 36 388 [0x6a26a510310030e103,0x6fe226a55a8da89a95,0x3140312785f11352b,0x34660c61e0624f0316,0x180316330638062806,0x2d641a99831c03]) (by decide+kernel)
def stopd6_11:=stops 40 [0x5b8e5ca2ec6f4924be,0x414950cf845075b694,0x411d650a0a61dc0a60,0x7b475a9184395e78a1,0x852460a65a14931e08,0x2f4eeb029a5d9e056,0x9aa0e73c082f4eb053,0x6ca0e704d88e4f3182,0xf3047587982987702,0x43852460a60e14931e,0x67c11d702229a5d9e0,0xa1c21d730a1c21dc78,0x2f421d7302f421dc78,0x610fa9814210525478,0xb9d67836c2f4eb9824,0x4b78130972dcf05e87,0x94d78170972dc25e05,0xea525ba938ef0825d4,0x6e12e11e53a948ee12,0x178c0c9]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 10 354 [0x852fc8ca212884a145,0x9797232]) (by decide+kernel)
def stopd6_12:=stops 40 [0x53c0ef82fa06cbc4b7,0x16e166d8ff4d76c2ea,0x861ae4883531af61b,0x6c298d784d931ae513,0x78481b1c6d85dca718,0xdc834d24b740d8734e,0xb04a96e6c630b73491,0x6f03e11e53b608f29d,0x831e1363fd35db1a49,0xe6a839e085b16f09b2,0x11b62ddb11ca839db0,0x17c2f6d8a71796c53c,0xe41e5b9e3f92ecfe66,0x20f2dcf07986d9d6a4,0x14934c1a31c2926825,0x67828470a48e60508e,0x65a730be3c1b638524,0x48478e7a423cf16997,0x2d5]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 27 399 [0x58a01d66c03d6012eb,0x90d5ae74d348b48f5f,0x1109695a90a43d6a42,0x120]) (by decide+kernel)
def stopd6_13:=stops 40 [0x520aa9dc68b84554ee,0x94877055854a439c2a,0x9dc49615690e724b18,0x855a410339c6252081,0xe51690554ee34b4855,0x5865a439c2aca2d21c,0x314e71fb4818a7585,0xa423cffd211e1569,0x15690e712d3447673a,0xf539c9342ad21ce5e6,0xe70ab2f74873855a42,0xee4053490e74033490,0x39e09d215e31290554,0x403482aa73c14a4155,0xd01d20aa9dc80690a7,0x3162aa538c5a415539,0xa03a439c2ad20aa9ce,0x291024ee82b4853855,0x4a439c2ad22049ce31,0x521ce316312538c58c,0xf4857c16a42bc2ac62,0x82]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 20 402 [0x148a290a2806188529,0x309844241e6dc48824]) (by decide+kernel)
def stopd6_14:=stops 40 [0x520dc9ce3f6906e4eb,0x54853a02a41b939e0c,0x8dc94e316906e4e740,0x6e4eb0ab48372738c5,0xd94e3163f690e7a490,0xcaf0ab1fb48738c58f,0x452b2be0d5215e920c,0x15690e70ab4881673a,0xa439c2ad22069ce5b2,0xe78370ab4873a07855,0xe42ad21ce156914ac,0xab4873855c1da439e,0x7a90a70ab4813273c2,0x612433cb65220599f0,0x78414857c1fa42bcb6,0xbd03d220699f08690a,0x216b95e4e237938a42,0x718de90694a72d71bd,0xe2114f22f9f040a7d2,0x13889695e5f3]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 33 410 [0x140201860100c31452,0xc85408879153c8a49,0xdfca55788520908503,21]) (by decide+kernel)
def stopd6_15:=stops 40 [0x89b292e25a476a8e7,0xb47748ece73654c4b9,0x1244bc9e84712f2784,0xe1344bc9f84b12f27e,0x6f8531de1446f84f1d,0xc4acae12b4112fa154,0xde164772f912b2ea15,0x1bcd8ca34b785b0952,0xf41339cd346fcaf34d,0x2d28d2dd3946f1bf34,0x2a28ee85f17e1747e5,0x9828ee3f19828ee988,0x4284eb9824628ee187,0xc51d67861c51d67a18,0xd67828454c52467848,0xe8630db3ac2843dc51,0xb0f714759e41714759,0xdceb3c1b66ce29230d,0x794bc51d67a1943]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 14 419 [0x2a9d428a4014f8fca2,0x16e3ffe68d2fe]) (by decide+kernel)
def stopd6_16:=stops 25 [0x6228e33c3b61ee2923,0xc9e1873ce19c6f3ca,0x30fe8eb3c30e2a679a,0x8919e68327848cf33c,0x232ecf7a1233acf0a9,0x15348c48c3dcbb1a11,0x99ef42a6719e1b70a1,0x4287d1d63421422a67,0x1436ceb1a14172ec68,0x873acf0439b39d678a,0x1ec36cf7cbb1a10db0,0x7b9d67844476ceb3df,0x919e1111db38cf1438,0x3c3b650e1ee]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 30 394 [0x512f78bc5e17546685,0xa70bf23b4e344a6c53,0x592b5e2e697c41a701,0x8f50b4c]) (by decide+kernel)
def stop_d_6:=((((stopd6_0 ++ stopd6_1) ++ (stopd6_2 ++ stopd6_3)) ++ ((stopd6_4 ++ stopd6_5) ++ (stopd6_6 ++ stopd6_7))) ++ (((stopd6_8 ++ stopd6_9) ++ (stopd6_10 ++ stopd6_11)) ++ ((stopd6_12 ++ stopd6_13) ++ (stopd6_14 ++ (stopd6_15 ++ stopd6_16)))))
theorem stop_l_6:stopL6 stop_d_6:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_0 stopl6_1) (LevelN_append stopl6_2 stopl6_3)) (LevelN_append (LevelN_append stopl6_4 stopl6_5) (LevelN_append stopl6_6 stopl6_7))) (LevelN_append (LevelN_append (LevelN_append stopl6_8 stopl6_9) (LevelN_append stopl6_10 stopl6_11)) (LevelN_append (LevelN_append stopl6_12 stopl6_13) (LevelN_append stopl6_14 (LevelN_append stopl6_15 stopl6_16)))))
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:665=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 354 354 665 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=665) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0xc817e16e40bfa858bb,0x235001fd500163e839,0xa802b1fc14f5001fc1,0x3f8014797c5f600be,0xa800fea80051fc4aa0,0xa00507f4ea800fe0cf,0x43c03e3f843c0163fa,0x780ac77053887803b8,0x912c40fe006d25f08,0x245800209b562c40fe,0x60081fc1220080a4d8,0xe0081fc00820d9fca6,0x4f67f007c40526c4e,0x28a7f12080207f002,0x80207f05680207e002,0x40525c49000209709f,0x30040fe0083a5f2000,0x40103f801015912e21,0xb7207f148802f89d,0]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 51 354 [0x9a65576b12f5694eca,0x657e71a83d4a01f086,0xad5a5e757e7a5671a5,0xe74b6b1a4134c3e7a5,0x2d69efa564d96d]) (by decide+kernel)
def stopd7_1:=stops 40 [0xc4801050975e0040fc,0x3f90840103f8020f97,0x2e9c0080a4b839c010,0xf8008a903f801014a1,0x7f04e80207e08a902,0x7f21180207f0ef802,0x240fe1d5005f0c7802,0xc0081f41b240be001b,0xff0040fe004093cfe3,0xc52600be2150040fe1,0x47f009428fe240251f,0x283fa700947f067809,0x40843e4b040976025,0x63801c7b863be2dc0,0x6380587b063fe007b,0x7b60ac5bba0c7007b,0x301ec0302c3dbf00c,0xc060447bae0180f774,0x1380603d]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 88 358 [0x55bb06416d1559264d,0xf3d10c38aaafa55553,0x5cb6975d50096d4abd,0xcbcd37c52d95cb2b79,0xb14a0a247294a6dbc6,0x4a5e4652cb94140fac,0x96d4c81923d7159a3f,0x37dae5632eb5972172]) (by decide+kernel)
def stopd7_2:=stops 40 [0x3eca16587d00c0a0f7,0x858fb285871f720a16,0xc0a163eca16447dae2,0x7d942d18fb2450b1f6,0xc3f8244a043eca1614,0x7c28f728f821f651f2,0xa56087d85394087d94,0x287f14e85f005352f8,0x21a4be425005f08b80,0x76700143e8a08c97c0,0x2265f802db2fd09ca1,0xdc7f4a17e47a00bf28,0x50bfd800a1ef400143,0x940b72fc013997e4ea,0xbf006a25f80281a67e,0x1152fc029b97e1ce50,0xa725f80282ae7e94]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 97 370 [0xaf46f8932d8ad2cb62,0x88fe2b38ff62b4a529,0xbf84d077b6266bd2da,0x9caf7cce5c083ddd0c,0x7c47503b0ebd323aa,0x5a86c5f5781dda0ebf,0x2aed01562f0e8139e9,0x78d9ab0b9045d59864,0xa01b086f4559b34575,0x2ad9448c45d988a3f8,0x17fa361682]) (by decide+kernel)
def stopd7_3:=stops 40 [0x42f87fca17e50364bf,0x8a4a3f8a04947d1499,0xf380204b7292851fc4,0x43ec31f016e5020421,0xc3d831ca0e3dc31ca0,0x43dc31ca043cc31ca2,0x21f65302c3f970639,0x914c07bc82980f7298,0xe9d25301ee5300a3dc,0x3d858f016f0d65301e,0x980f7298021e65302c,0xf4a043eca60447bae2,0xb1aa2bca0b1843ec6,0x1fc304143f8414087d,0x44c7f701050fe10507,0x105051dc484143b841,0xfa425285f0829f0fe,0xa2c1c7f14581]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 105 360 [0x1d9fa5b02e402e210b,0x4e9bd52fa8f95cb635,0x65141790ecfe0bc963,0x16f5105e4b0be05e49,0xfc537c0bd9299340bd,0x7b25326817a017c051,0x82f80a0bd03f8a6f81,0x7abc8c5676945d3d65,0xf496d2d324e81790d3,0xe5f4be24e817e27f05,0x604060005fc97c0f2,0xc200c19df830477fe,0x8007f060805fc326bc,0x3d2b39418301]) (by decide+kernel)
def stopd7_4:=stops 40 [0x3ec914087db02810fb,0x22cbb281051f650246,0xe50b6cbf2430a1ee50,0x1c28f7131285d96d8f,0x6e17250bb2818a5d94,0x1e942fc20ca16fa8a1,0xb0a16f40a16e47a3f9,0x732fe1b4a17f60a177,0x997b78a17a4e63f942,0x351285f8a0942eca06,0x2ae5e84e942f54dc7f,0x163f8f142ed4e47f28,0x27f048960c13f94ec0,0xbf4af36b7c5bd62c18,0x496587f160b12f829c,0x8822c7d848862c7d08,4]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 111 383 [0x65348aaaf4b0f291be,0xed0e0c300c100c29e1,0x618961c92a24ab42a,0x38b2d3949ea9418305,0xf20e05583f7f3f9b28,0x3b461b0ab871418727,0xf5961f5a0cff0e1cea,0x96609c34c1f5a7fa78,0x1f28642ae1e53a0c2,0xbf159b39459b743f8b,0xe3b0fdff3f18be21ab,0xc2d13a37c69d89a7a3,0x40abcf6683100b2e]) (by decide+kernel)
def stopd7_5:=stops 40 [0x62ec2bcb17aa7a58bb,0x8b2c3f843e2c7f2149,0xfbe2c28f704f8b1f6f,0x458fbf058be1cf2c4,0xc3fcb17c6a658bb0a7,0x58bb23f2c5b8e9962d,0x8ac58ee0d58b1f45a2,0x760ab163eeb16707f0,0x8565f0ac962f8db4b1,0xe1b50058fa2dd0be00,0xa40600593a1170058f,0x70600593a0c00b0e4e,0x600593a0c00b224e9,0x2d193a24180164e98,0x593a0c00b0a4e830,0xb27418016f89d06786,0x97c18016509d4e0c00,0xb25c600163780216,0x1210]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 91 393 [0x7998be442ac5ff8f3a,0x50bea7e009be6648dd,0xd1ca14e9a97c9fa68e,0x6cdf5a5a395ef4a374,0x68fc75d4bb7e4b69ef,0x54f6f7cadaf1eb2d3c,0x24a6c475583bb2f295,0xb6d3cf37c937c937d6,0x91f349a65ff8aeaf58,32]) (by decide+kernel)
def stopd7_6:=stops 40 [0xf0053f2f84002c292e,0xf07d802c7d0ad802c7,0xb1f423258be007d25,0xc7f4b17e22658bf380,0x8bfd800b1ef400163d,0x60d33f42dcb17e4ea5,0xd1152c5f873962fc01,0x17e1b258bf005855cf,0xbcb736b5412dc7fcb,0x896587f1636f2f90c5,0x90ccb17ca866e257a1,0x17c5faa8a57c37962f,0x5871f6303163ed0d4b,0x4316547dae0c58fb0c,0x82c7f182c4f8be962f,0x82c6f082c10a7f0778,0x420b1f420b68378c0,0xc1058fe]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 103 393 [0xc750faf73f8198087f,0x9793fe078220f5e597,0xab06342b157e06304f,0x80c81ef031e031c148,0x1da8f819109c53e0cc,0x28ed03260b4f832478,0x2c792ea0650f3dbb9e,0x536c7419a0d0668f03,0xa3b42f8d06703419b0,0x5af1ebe160ce1e2fe9,0x793e5f833a2ff66763,0x67ca7e067cf033c53b,0x1a101a025f033c530,0x68c47681a2]) (by decide+kernel)
def stopd7_7:=stops 40 [0x3fb8082c7f082c38fe,0xc28ee2420b1dc20b26,0x8b2c3e8416f87f082,0x7d165838fe185961fc,0x63ec116947d0bf822c,0x8b1f608b5a3ec35c11,0x8b1f608b0439f61ca0,0x1168c7d920458fb600,0x7f2430b1ee08b0a3ec,0xcd2c5d94a962ee1c4,0x8b71012c5d961c28f7,0xc4a4b17610658b7d45,0x4f962ef6162de8162d,0x512c5f4398fe7c63f8,0xb17c5834cbdbc58bd1,0xfe7ca3f8f0962ec524,0x43a8]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 79 420 [0x7f20a8506a2f126d5e,0xb3f4be35997a510a04,0xbd2a7e5609be572fa5,0xa9554bb793e48160f8,0xdb3a62a1548100b3f0,0xe32ec9dd58419b0e58,0x47ec7cf4fa7d9453ec,0x4bb798c53e6f8bf07e,15]) (by decide+kernel)
def stopd7_8:=stops 40 [0x62ecb0ab97a13a58bd,0xc5f43b8fe4fa3f8d39,0xbe2ff005f1e2c5dcc2,0x41fd3800589fc86e00,0x496e0151d61fc002c5,0x8043c97ca923b848aa,0xe117002127f084f42f,0x7d2f93ac017d0f600b,0x849f42122325f008,0x43f97f4000849ee70,0x9101d0fe1090d92fc,0x910c002274123d0be,0x24401bc12246a00fe,0x29260911820026c6,0x7f08008367704888,0xf412200464fe09115b,0xc24404409ee1227001,0x34be00a965f073802f,21]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 97 425 [0xa5f95d4cc5f785a7cd,0xc5f1d2fe98be66a650,0x296d2bdf4a765b3a78,0xdf4b17b7d17b33f1be,0x83dd872fd9b86e97ee,0x6bd3975c1bdf218ca6,0x97b0045b0a7755dd7f,0x5a1092dd764adf65e5,0x975fcadd8fe013e290,0x12ca3f8bfd]) (by decide+kernel)
def stopd7_9:=stops 40 [0x12fa20c017ca9ef8b7,0x221cbe0110a5f741c,0xf8e001c13ea224017c,0x5393b803bc0214ac3,0xae2770077882770077,0x920807c7b807c4f67b,0x87f567ca8ef2417c5b,0x5c03e3f9f742f803ee,0x7de8fefc01f0a4d84,0xf8526c1803e089d0,0xf40149b07a807c7f06,0x1f1bc01f0689fc01,0x1f0a4d84007cd1363,0xc03e3f84007c292610,0x960a4d83ec03e3f856,0x32f8be00232f8fe00f,0xb1c00f8fa3801f1fc2,0xc1d601f1fce803e149,0x6b807c7b807c29c26]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 87 428 [0x9d8eadca0d7f95eba5,0x3fd87f2979b147f1fd,0xd872ddd8d38aa5a1b4,0xf33ae40121fc02214d,0x843620d925f9204f1a,0xeeae23fa035b454568,0x57b4d9b0ff610eba06,0x94b77d760fc5af760e,0xb6bd8025ae012096b]) (by decide+kernel)
def stopd7_10:=stops 40 [0xef11600bf21700f8f7,0xcbfd401f1ee01f21c9,0x1a00bfa001f1ee010e,0xf8524e27e01f1ef1,0xf0ac893909807c7ba0,0xf8524e00f7451ee01,0x3c017e01f0a5093ce0,0xdcf007c7d86cbe2fe2,0xa57aa8802f803e24f3,0xb7c6f1cf0038dfac10,0x11225f0538548e3bc,0x92fa24c017c153d0be,0x88c97c02254be15b0a,0xa2065f1c001527d054,0x3054843e8121e97610,0xf053f42f829c0743f8,0x4e22e00ee0a71b5007,0x8d4ff003fa25c017c1,0x14e180044e]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 60 436 [0xcd5fec4cd0a6ed2ff6,0xb83720ffae428ff61f,0x3726bddfcf459bbbe,0x6f00706ec06e8f58db,0x541cb0f541ba506f00,0x4b293a6a2d78df43d5,0x55ef037a7bc0de8845,39]) (by decide+kernel)
def stopd7_11:=stops 40 [0xc3d401dc14e46a00fe,0xc608009744c802f829,0x3d9dc14e2000e4b829,0x3f829c008c9fc2001,0x3b829ce003e829ce0,0xef89b005f0538758,0xe4b53b4017e14e1e6,0x97c00713d9ee14e680,0x3d874c00e3dc02a9,0x803d874c0403d874ff,0x403d88fff003d9d0e9,0xd62bdd11f803d88fc0,0x9d005f561c3867796f,0x2f8044f97dd070cbe8,0xac6f1c003867d45080,0xac5f0ad80ac7f2aa80,0x770809b01592e15b,0x7e5f1208c007b92088,0x756e85f00add0fe008,0x8b80ac7]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 68 446 [0xde94023fa517a2ffde,0x19a10d7f4e9edf5d97,0xf8a5247294b77d2805,0x9d2b85efd95347e96e,0x483ea729a21309aaf,0xea2492a5b57f67b5f8,0xf6527d9e8051]) (by decide+kernel)
def stopd7_12:=stops 40 [0xf008a32f8300ac113a,0xf07a80ac7711a80ac7,0x2e18200564b8c00ac6,0xc7f008a52f8400ac39,0x158fa119ac5f00119a,0xe1ac7787580ac771c0,0x6ac10fa2d1085d802,0x15f5a02a3b83565477,0x802dcdb43003e8b86b,0x57005f00e88567f453,0x1d156cfe01d1564fe5,0x1d1574fe01d10fcfe0,0xfea403a1fcabe00be0,0x87f2001d0fe01d0234,0x3a1fcc00743f8074c,0x8074147f00e918fe24,0x64be557e85f7442b2f,0x7455b2fa2a7a17dd15]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 70 452 [0xb28d5b7d93d412967a,0xd4695156fba72f89f2,0x7360f9e5283349ed94,0xb4b0f974669cd5e46f,0x391b138a5297b14397,0xa39653aa81f765e5e7,0x9e752f2cb770eecbf3,0x94e]) (by decide+kernel)
def stopd7_13:=stops 40 [0x42fba21f97d157d0be,0xabfd0bee8aba5f456f,0x742fba04697d4ba17c,0x742f98742fba642f90,0x802fba0a2fba462f89,0xc01594be00ac65f2b0,0xc22e0051dc4845c01d,0x3f959c017c5c7f801f,0x17dfaf003f3f000b7,0xe7007f2b5802f95a4,0xfe20a0071ef15e3ffe,0x1625f04186007ba208,0x89d060010211380d,0x7c20a1800e4d841430,0x3b880c3003ba2cc31,0xfc18009c844e86dc30,0xdc14a0071fc3029401,0x4829401]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 84 458 [0x923d452ca4f5bbb0e5,0xdead5452c3965decb2,0xdefaae52cbddf7ca50,0xaba38b8bde4f6aca6e,0xfbe8328864341f587e,0x6775a465e5a4b40180,0x43fbd92654f7de34cd,0xb5c80221f798bd9db4,0x3a214168b5d08a241e]) (by decide+kernel)
def stopd7_14:=stops 40 [0x741a2d4be0a50028ee,0x300f4113a11b0c0022,0xf220802f910407a3f8,0xf00143f47f18080f47,0xd1dc03d0e3f8600f47,0x86007d00f4a0ee9c03,0x2274c0300089d213,0x5274180048c9d120c,0x4e833c300089d06001,0xea70600113a0c0027c,0x9f4ada00be0c002284,0x7f121818026c180045,0xbe0c2265f0600226,0x38526c2621801f4886,0x314fa56f005f0600,0xe95c4017c00f84be0c,0x1eda83003d82e43003,0x17c3fa1801fc106180,0x1801ed403003d87f43,0xd8]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 75 470 [0xe2bcf65c53d243a87f,0xcf7e34689ea5cf7ce2,0x6eda4df4391be87237,0xd877558ba1ca4240fc,0xf522afc6c8403e066f,0xb68951a0cd07e06f70,0x8ec3d28ba1d5da9c5d,0x58aa1ded18b]) (by decide+kernel)
def stopd7_15:=stops 40 [0xf4ae600be09f0c00fa,0xcfe2750c00feb01801,0xba97c182dcbe0c002d,0x800699f9783003f002,0x95dc017c2821801f41,0x83001153f83073803f,0x7e04e86007e061152f,0x7d0d386007d06002ae,0x5f06001b27f10c8600,0x1801f400b74be0c1b2,0xb0c00fa0c3fe00fe3c,0x488d401fd16e00be17,0x303d401fc46a0051fc,0x483d401dc1ea0071fc,0xd95e4017c1ea0051dc,0x26c015ecbe24300404,0xbe57d005f0080385,0xa80403d802c097cafe,0x1060201ed]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 108 399 [0x4e6fc6f3d57b9b07cf,0x203bc03b403c017ac4,0xefb3650ee0669d703c,0x1441e22ecb0c7cf72f,0x54a1d6c19b76741db3,0x2e11266bd6fb0ef7de,0xe0f49aa0790078ce31,0xbdcf541dd09c0f280e,0x626b3b0ea83b23d342,0x9c0798f2b36556efb7,0x6bc07a4079807a007,0xd603d403cc7bcd079c,0xc3c1e715c1eb254f83,0x1b2ca697e6]) (by decide+kernel)
def stopd7_16:=stops 40 [0x2fb600807b500100f6,0x6f00fe373805f2c180,0xbc0201f816f00be001,0xfc01614be010034cfc,0xc007bc5c8fe1ce0201,0xe37cc0c006f87e8,0x3980028cf3048019e6,0x880038524e48608009,0x1bc2039caf1016e57,0x29bc1de0341bc603bc,0x89bc6000429b860004,0x17c0340689bc60006,0x88e3f86000d13fa2ec,0xd13b90000d13e8006,0xe8037800688a3b8900,0x1fc1fa304004d8c07,0xde0fd1000524c4fe20,0x8003c62926300078c,0xdf1000fa107ce5f]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 72 488 [0xe507a8257e2fe6d5ab,0xc36db5ed2f2e5b55a7,0x8fe0f60a5503da581e,0x7bc07b007b807b47ba,0xc7f07b8fb07b407bc0,0x1f02d2a36f7a5c6d4,0xe4581f11cc41f001f1,0x425540fa094503e603,0x503e80fe0f98a1d03e,0x5dbf2b4f5ecca55480,0x6d6429]) (by decide+kernel)
def stopd7_17:=stops 40 [0xc0c10011e3020f9cde,0xdf10011a302000e478,0x438c0800b0e8d180,0x378c0800290e30484,0x1800de300021bc6010,0xc60034378c48006f18,0x46f183400de300071b,0x469bc62900378c004,0x86000de308001bc600,0x9c6000a378c1200671,0x47860801a11e300051,0x3890801a10e100340e,0x25c6ea00be100340a4,0x5c0840014971204200,0xc20004149712100022,0x4984000bd3b8744017,0xbe100044cfe2430400,0x5f481000524c2044c,0x3b890800d1263d90,0x3cc4]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 164 501 [0xaa6cf5107c9d730953,0xa7e009876b23f88558,0x2354eeebf9287d5dd7,0xee893caf6bd18b364a,0xc76ebb249f5124bda4,0x2a0d12855afe24fea7,0x28f54d47a9b4bd5169,0x6b929354f692546af1,0x754a656bf48ad94a25,0x5289541e0eb918938a,0xeaa0db8ed252eac4a6,0xf2c7c45eaa3491fc94,0x12112b12f1526aec75,0xfc42b9d2a745ae5af8,0x189a8f28f802b54ba1,0x462249d2bf4afd198f,0xd57ebdc2248d178925,0xbe892d95be2485168b,0x961a30978eb9e89238,0x884a3e5e245e3f46c,0x31f2f125c6964a2f10,0x2d17b6a]) (by decide+kernel)
def stopd7_18:=stops 40 [0x70a4984001c2936,0xfb608007b501000f61,0x7e080028a770dd802,0x7e05688007f083880,0x47708001267f056880,0x553b84000b73b84001,0x3f84073803f84003,0xee101ce00525db84,0x970718800292e101ce,0x7c20008a9fdb840014,0x3f02744003f8408a9,0x3b84001573f027440,0x949ca5c00e3dc63c40,0xf3fa2f4017c0070a08,0xe8bf15b007f0ad8053,0x4856c01fc2b602304f,0xad803f856c00469fd,0x6c00a3f980ad803f90,0x7d803f83ec0043e85,0x7d803e83ec00e3f86,16]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 67 515 [0x4508545428219095ca,0x812515b1bbdf89015b,0x1513d72bf4410905af,0x287f24a69fbdb78624,0x9977e515b2bed58a51,0xfc559e9210a010c010,0x5da25a68549a887f21,0x9efa55aa95da07ff55,0x1e954fd2ac94addf]) (by decide+kernel)
def stopd7_19:=stops 40 [0xb3f8804017c60600be,0x587f005892f802c08,0x161ec0160e149b0668,0x280587f6c00b0f6a00,0x680587e08380587e22,0x380587f17180587f05,0xfc02314be011865f07,0xfc48008c9fcc0008c9,0x7c0046451fc0046631,0x21f4701003e801829,0x383001f40162cbe380,0x3ac6003f9d12180136,0x3e9634017d20e003e8,0x38fa380071fc70034,0x71fce800e149b1c0,0x70d003e802c797c1d6,0x5f2e3800fa5c7001fc,0x3007b3ad400f659100,0x3a08]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 99 422 [0x533965f3df14aae547,0x3ea9e9f547d51e7480,0x655d7954aaf4a3ffa5,0x10d86ad217410d12d3,0x906ae537e81b51956c,0x7f03d7060fc0eeebf9,0x43a04381de51b5bddd,0xe021e35c21c3de91d0,0xfef4a0eafd96ef5c21,0x21d0220021f0ffabba,0x5c221022135c22015c,0x611108e9edf4be060f,0x446034]) (by decide+kernel)
def stopd7_20:=stops 40 [0xf6380151f4b2600be,0x223e9d6c007b3aa00,0x420e00fc394801f470,0x800234fa7415a00fc7,0xbe388001f46ee00be3,0xde4be380321f4b2a00,0x1f49f518e7001f400,0x67001f4703a401f470,0x1029f46f67001f06f,0xc69f47001029f070,0x27001f47165c01f470,0x2cd9f47002cc9f44f,0xa7001f470ddc01f470,0x1bc9f47002cf9f4b3,0x123800fa607001f470,0x9fc7000a3e8e008c7d,0x4cfc757801f8e8005b,0xbe241d600ee74003,0x168c017cb42]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 145 546 [0x85e931344c4527d283,0x57891953a7293d5008,0xaa767533a019442c0,0xdcf4deb2e266dcf958,0xdd2d72f032941f775f,0x729de739e997be7941,0x1a7283eeebf8e90590,0x616bdb585a97425eeb,0x57b4cac4d73d274a52,0x769524ca4c5d53d765,0x949566eb2352a79fe7,0x529e89799575ded92a,0xd5f596a94b5ee93294,0xd185191851c699d890,0x6da41100dd20b474dd,0x14d]) (by decide+kernel)
def stopd7_21:=stops 40 [0xeb0028ee741ce00fe,0xb121801c26c01694be,0xf6d401c1ec0070a709,0x7b5000e0f608300e0,0x383f041c0383f36007,0x383f0005bb83f82b40,0x1c1fc0034dc1f9780,0x828cb2fc146497e1ce,0x397e00534bf0416e5f,0x422a5f8cf802fc107,0x72fc106c97e00df4bf,0x1ce10bf0b7085f8030,0x7a86c842fc454217e,0x8c007ba23802fe80c0,0x1c01fc4900c009389f,0x5b96e30005b9ee305,0xf243002849c0362dc6,0x193001fc30364b]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 91 539 [0x84c7108fc08fc08f42,0xd765e824035d54a08,0x6cbd33d4f597adb090,0xab45a50bd222abf2b5,0x831f2a342ec59d7859,0x3e067c5408f819d75e,0x3442412c2fd4069cfe,0x5cc0575a5d6b5c2422,0x6fabad2d8b18bd8aa3,0xce24ad2b848804860a,0x5d69645845e455f5fb,0x1409085a120010e8c1,0x5eebdb5e510914d709,0x175a6]) (by decide+kernel)
def stopd7_22:=stops 40 [0xf73c3001f600a64bf,0x8f7600044cf7215180,0x91fd12444cbf002262,0xec01a296e22628b744,0x85b800b7687b9bf802,0x70499fab4e00bf0b76,0x801c7f200038524e00,0xac893909801c7b8a3,0x1c292700d851ee007,0x200bf003852849e70,0x7f06c8e2fc68c717e7,0xe3ec32400e3f66001c,0x669ee0071279ee7800,0x8767bad48ffa804,0x6a089600f6a08765bd,0x97f19e00bfa0016acf,0x27e2d6856803f2906c,0x5802f63447f0ad0061,24]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 64 534 [0x2faadf5b6f75fda8b6,0x257974d8caf30b44af,0x8510908b2e5452cb9d,0x3a21572a09180918d7,0xc24535c248024735d7,0xc24835e6c24735e6e6,0x6da8ffa971543a17d2,0xfa5945f049228752ee,18]) (by decide+kernel)
def stopd7_23:=stops 40 [0xe214a00fe13d4000de,0x2513f829400499fc1,0xb8fb47f007da5f8788,0xa3f808d32fc51c00a3,0x5af2fc005bad79fd1a,0x10b72fc2dcf8cbf0b7,0x7e005b32f96c47f5b,0xa5f5e005367e226de0,0xeb8a3fa35c7f00b6,0x1475cc0028ee8d91fc,0xc454f94bf8db1fcf00,0x833f16dc7f5b71152f,0x547f0089e5e84e803,0xb261a5f000d930d3f9,0xb721b25f86c93e97e1,0xc97e1b31ba5fadc8fe,0x89f4bb3c7de5dc6f86,0x7828401f47]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 115 586 [0x1b00530a10908654d3,0xf5982a77982c2d0ff6,0x6594bf3b6f3055ed91,0x51fd98a2d315e5a9b3,0x292b4939ab9ea16168,0x7c0fc4e162288e8a3a,0x7de3554c6bc98d7b74,0xba957a496d2b2d9d31,0x2aabd0bdb155e85bd4,0x1459b56299d317ddf9,0xe12efc98bc62b7f5e2,0x37e70bd144ce9e317c,0x70b1344afc8b215]) (by decide+kernel)
def stopd7_24:=stops 40 [0x3c00914fb1a13c00fb,0x7f1c200bf3c00a04fb,0xde39c7f8e51fc04719,0x61ce36a1165d924512,0x7236a5dc748fe4845c,0x8ff1d63f8418da96e1,0x825ec788ff1de3fc76,0xb09d0c12f63cc7fbc1,0x304bb8f51fc69c304b,0x3851332dd6eea17678,0x5e484cea1ef516f4bb,0xa4bb5bfa85d9c39479,0x863d42dd14ea17750d,0x1509fa815e5ed4c05b,0xbb255061ef5022cbb3,0xcd42eea06297626350,5]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 76 596 [0xedb442bc12b0d2d332,0x6eef7c12b87ad38345,0xbfbe9fbe587aea1d7d,0xdf7a3951dd86bf9baa,0x8be159b7d5e359ca69,0x70fd2cad67590a57f1,0x91c3971ebe5fe5c7e5,0x17f955c597c2fd6b7]) (by decide+kernel)
def stopd7_25:=stops 40 [0x2a17610750b7d550b7,0xb868aa5b9c2ae096f6,0xbe5c52fb2bea1c497c,0x925f147ae395f5094c,0x91fe3dc7fa978bda8b,0xf6a10d97c28350bb8f,0xf47e8ff1f63fd409d2,0x5dc7f8fe7e63fd4985,0x4817eb962665b9ea8,0x33209389f899903de4,0x17e484cc82849c9201,0x903dcf099903ee40c8,0x4147f291645f10a899,0x47f0830c40f79071fe,0x61037c3f46103de42,0x3982028cf3048819e6,0x48608209]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 88 600 [0x1865ec7aabf2c3965,0x1f43f1a4af5972fec,0x7e37cfed4b2e3f2316,0xbca9b4e2d78d172cbd,0x865f8b17d29d16de50,0x9dc62f2e71699f9fda,0x2d953a7b77f5ded2b5,0xab374ddd16bca6cbcb,0xd2973a7ac9d0fe01bb,0x2e34016]) (by decide+kernel)
def stopd7_26:=stops 40 [0x2fc41c595e52220af,0xc209389f8c207ba239,0x207f121841424e4900,0xf0c207d94c902fc64c,0xf9bf902ec8546103dc,0x85902f642c7fa43aa5,0xa3f948ae697f21a3f9,0x74878ff7887481fab9,0x797e7880a3ae610147,0x4e3481f8b9e3fa2bae,0x89e5e84e90f903f427,0xd55d12fc75468cbe20,0xcbb1d59112fd7447f1,0x2453ecf1f99767943,0x9e083e8f102813ecf1,0x8fa7980b7782021f40,0x13cb47dbc945d02792,0]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 88 358 [0xb962cbd8b147114c6a,0x22cbe5fe5165cb1db7,0x804e84b804b612beae,0xaaca68b37d284ba268,0x32fe252a517e0978f4,0x314a1af4a12f8cfd8a,0xcfc12d84a514344c5e,0x5c0c9ac62f250d1a54,0x35bbbdf04c01a54cc2,0x68334dca07fa9f825d,0x3cac9e587e86]) (by decide+kernel)
def stopd7_27:=stops 40 [0x76f02c4be0e504f0fb,0xcf05f066bc2ede0459,0x176f03fcbe101785db,0xad785d841bc2dc2e5e,0x369e0a3974f024cbb0,0x820fa7820a1f461e08,0x49e083a9e081c7d0c7,0x79bc2928fa782051d4,0x80fb0c77859863bc28,0xde602cde14c079bc29,0xd74de0e3cc6f5e143e,0x3cbb29d785d8f2bc2e,0xc8abc2ae44de156f0e,0xc96722ef0b3782165d,0x782865d987bc2ede48,0xc3cde0d4976f02c4ba,0x1e2249764863]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 72 609 [0x797f361c5fa99bef2b,0x1a0110929344a45139,0xde874ddca20f81a619,0xc170a9dda96ce99087,0x4b35ddaf004428551a,0x52bd77681dddadad25,0x7daeed4be7aeed349,0xef57b6c39285ddaa7e,0xa6]) (by decide+kernel)
def stopd7_28:=stops 40 [0x525dbcf05d3c1c28f3,0xde0b8976f03fcba78b,0x7859841bc2cf53c2c,0xf0bb782a25d6c7859d,0x1f5b9e176f0524babc,0x9ce24a1951dc24a182,0x94e24a3851ce486092,0xc24a57de1252bf5092,0x30332089c06c0c8f6d,0xf833208b3e9918897c,0xcc8fa313645f14fb22,0x4c8de0830cc8f60b90,0x60632378c32086f180,0x671824c8ce30c871bc,0x9262430432498c3214,0x365fa9aca2f84321c2,0x894d91fc0a474bf052,0]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 75 616 [0x6bbd5e873aa1349dda,0xa06cded78a296f4d06,0xce6a5d40e016068947,0x9cd359c33a66d68d06,0xa99b3f1a6836766675,0x2d7d917b289ebad760,0x34171a802d2d085ada,0x1a0d6880584a24f684,0x3d6570d5839a2]) (by decide+kernel)
def stopd7_29:=stops 40 [0x62dc62ea96e5fec8be,0xe315645f323092f993,0x43cd90eb97cc8a6cb,0x60f45b8b5e02dc31c3,0x1ee1b0043cc360587b,0xbae3f86c0a8f75c1b0,0xa5021f723e3faeb8fa,0x7c908fe20a5071ee20,0x421f636e50af203285,0x8d94087dc918fe504e,0x9cbe29e821f724a3f8,0xc3143dd094317c1a4,0x5976a263f8b5cc2f82,0xc304af1e50c12fcf0b,0x3c304bf1b70c12bc80,0xd25218be1430c12fcc,0x47c30609f]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 91 622 [0x2c117230bf7952ea5,0x2fe50cb2a39442aff5,0x6ab7563b2cbb15476d,0xa96c6d3935e66765a6,0xc3d9ee5b7ad6660d99,0x7f73ea7f97636a1d96,0x40110f89ee7f1fc9ee,0x767b87e95eecfb5337,0xd6b289d9af1a69d436,0x12b397b3dcb8fee951]) (by decide+kernel)
def stopd7_30:=stops 40 [0xc304d8609fc1a4acbe,0x4081089c041860c13d,0x8081087d2ecaa2bc34,0x80814c7f70101027f0,0x99a1025dac081087d0,0x3820421f61021151f2,0xc1021165d84085897d,0x4bb0ff0812fbc04097,0x4be0830812dc2e420,0xca2a3fd80812ec5642,0x5a3b9e0812ee604097,0xc10fb1050d1022752,0xc38f71e50c10fb92f,0x509f63ca1a4c4fe1e5,0x2725b8f28e2dc79431,0xa92eca7430d49f6bb6,0x86087c94e86087d861,0xe10fb0c71e62e7d94e,0xc10eb2030c10eb0c71,0x1b70]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 69 626 [0x493c0d52ce9b29b2b3,0xeac9361f9e68335f9a,0x51b0f4bfcb0f634d7a,0xd77e41c66ca6b5e39,0xf4bf333b0fe00d842f,0x1f1be37c6f8df4bf4b,0xa2929c24c12929c24c,0x196]) (by decide+kernel)
def stopd7_31:=stops 40 [0x6610fb0c272102ed32,0x167d8688272113a0d2,0xc21f62e218bb1710c2,0x821e61842c21f21842,0x8d91e1857421e63221,0xd0c10db13df44789e8,0xb71ab10b2fe4d46f13,0xc9f1ab15d2dc6446ac,0x2cb71ab31927c4f46a,0x42c9f15d10b2dc6444,0xc42cbf31910b27c4f4,0x27a3224b8858e2fe4d,0xe27a2ba4b8c898c92e,0x529ce9e23f98c8ae92,0x528e1473c9c8fe4860,0xa2044e846c40608950,0x821f72761821f62361,0xd3f8c3c31109f661e1,0x70c2863b27d8614393,0x1850c90cf]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 65 630 [0x757ff1be94d4f99f8d,0x3b63b4bdad0dd7baec,0xe5a3eb6bb3db59ef5d,0x2ad5aca28ea6f1dad2,0xa016b69adaeb26b28a,0xc3f2b5fcd67e3a5156,0x30e5e59799]) (by decide+kernel)
def stopd7_32:=stops 40 [0x406f4112a0c28610fb,0xd13d044e8349f843ec,0xca0fa3f8c0450cbf0,0x87e8b7143243f47b98,0x2864865fca18a196e4,0x8f1431c5f8a192196e,0x8be9451fd3cc7f31e8,0xf47bd15733d15c16be,0xf423e1821f48b21821,0xc47c31509f44aa1821,0x5786087d857861a93e,0xa0c7225d85786087c8,0x15e1821f415e186a4f,0x38a1821f415e1821f0,0x102ed327418e4421f4,0x7c305d9f4bba18be0c,0xd80c1767d062e72f82,0x78c06086d86085087d,0x5c44063e83bc3683]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 70 471 [0xaa5e5fc6bdf8f5af33,0x5eb16591e54765973c,0xd67a5175d850714d94,0xe960cde48a8a6cebad,0xd9bc0cde303f78dfff,0x9e8dbe5fc184f41a99,0xe222acbed7bc693bb0,0x13d9]) (by decide+kernel)
def stopd7_33:=stops 40 [0xda0214de3018214de,0xc10a7d080c10a113a,0xa38fe0c10a10fa171,0x1018fa0da0344da0c1,0x406468c080c111a0df,0x87d080da022346037c,0x89d0645d087d22d860,0xa18203044e830c4060,0x24203044a840608993,0x1827c4e840608292a,0xc2030459f43a218be1,0x2645f0c5f121820324,0xc7d065df2f84061c29,0x18fa1bb0c5f04f880,0xa8cfe0c1363b27d581,0x71fc1826c21f41826c,0x22741918421f41826c,0xf860658113a0c30cb0,0xa5f06581167d100862,0x81a21f4726b0be0c54,7]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 98 636 [0x2e8ddb060c020c4256,0x1057a9b1752ff98ba6,0x4b2a9fa994bfe97c03,0x2e0d03311307e36983,0x503a07a5adc3a06635,0x4b2902a40a84281d18,0x2e7480523cdf10501a,0x15d2b6ae94c951d209,0xffa27f03fa96d20140,0x97c847db62164e88c4,0x46b3fa0194c4620783,0xf7cecceae54b3d3e9]) (by decide+kernel)
def stopd7_34:=stops 40 [0xc63610fa5e10c10fa,0x41a2044e980688113a,0x1020a4e834409193a2,0x30c11330c10dbcfa0d,0x6087d21986087d120c,0x6089986081627d21a8,0x821e61fe1821f44860,0xc10fa0830c10f3d41,0x8dcfa5e30c10fb159,0xc10fb0c107d4fb0c1,0xa21821f439618bb1cb,0xd5e0c10f9bc1821f62,0xd86395087d8a486087,0x821f6bce10bb5e5085,0xd7a421768c618bbdc1,0x7d90d86087d2f5842e,0x7d04e86087c84e8608,0x10bb2a90c5d9538608,0x303043e8b742176142,1]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 79 639 [0x51bd0eccdf1accda7e,0x7bf03cdf43978da6fa,0x957a0a0496b66f4dcd,0xa6e6bdf81ee152fe6f,0x7c69be34df1d34d70a,0x66f85f8df4bf355463,0xcbece5f9c2a359f8d1,0x3ace83e0794542ce]) (by decide+kernel)
def stopd7_35:=stops 40 [0x1790c10fa0c90c10fb,0x7eb8c44bf1350c10fb,0xa3f97060b13f8c4551,0x63fb8060b13f83058a,0xb3ee7060b13f83058a,0x72dc3045aa3ed70608,0xcf018fe1853e5f8609,0xb181fe18fe186265f8,0x1fc30c74bf0b91818f,0xd8b7b03031f6305643,0xf193031fc30284bf0c,0x9fa1923031fa18a64b,0x38b73c3031f6303155,0x5aaa3f8e4d517e886,0x60b53f8305aa63f83,0x87f861c7f1898e2fe7,0xfe31d1c5f85c861c7d,0xc7bd80c38fb1590c38,0x37061]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 92 646 [0x2b23f2306cfeb33d8d,0x8bf14ec394b933affe,0x913f6a2ceeabffac2f,0x25651d27157416922,0x73b614eddf0a5658ea,0x5e8dcef856763af7d7,0x67f17e2b3f8bffb2e7,0xe67616de9b2b5df8bf,0x6be67ab316d]) (by decide+kernel)
def stopd7_36:=stops 40 [0xe3f8284717e70218bf,0x871f61921871fb3030,0x3e19194fa0c90af3c1,0x63973e827c318f9f61,0x33862eec063213eec0,0x1d3eef4a497f28e3fa,0xf2963f8621d2eef062,0xe53c7f0cbda5f4a68f,0x7dee0c3ae7f6e9512f,0x4c7f0c6465dee0c646,0xa1887cfb09d9552fe5,0x47f9571fc310f97613,0xc92fe56c7f1231fe56,0x1e73ec32657cbf95d0,0xe5847f0c3ce5d86486,0x5e921b3187a864692e,0x258c7f1b3bc]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 82 654 [0x14ef58b63b1b538ad6,0x61cd4a4e8b3777ccc5,0x83dedaf13b39b27b77,0x1a683da59a77c0d9cd,0x5f785f0a0e29a0e7ff,0x1b7142cb3ff8d345da,0xab46f8d36c68b16535,0x12cbf55fde0d9b]) (by decide+kernel)
def stopd7_37:=stops 40 [0xf2df305897c367b8bd,0xc4b746b1998f546b5e,0x8a3dc4662e93f8ba57,0x198be5f346d2bf3174,0x2de597316e1ff98bef,0x5515e732bea57cb3e6,0x182331fc60466378e6,0x3f04661c7f0c1198fc,0xc28ee242331dc2330e,0x486663d490ccc7b88c,0x5be61c28f5cc3851ee,0x7a198b7083cc5beacc,0xe63592fe5a47fd998b,0xf662f4547317c6b23f,0x8bf149cc5f660d32f6,0xf7662f438f317b2d79,0x90c0f539]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 60 659 [0xfda23613a35efa2fe5,0xe401964b751a017f69,0xe1401365da6c515297,0x4c24b9d12e544b8d12,0x6a24f9204802215090,0x80607a50cb2092860,0xea2dea5a7cc2213654,0x99]) (by decide+kernel)
def stopd7_38:=stops 40 [0x83d470a39c3d42d4be,0x4c217dcbe243044049,0x8b78012e5b88803852,0xf1fe5b47f8090af80d,0x5f4b88fe6bb00be96,0xdc01d72fa5cc7f2098,0xf9771fe5d47b04bf25,0x27647afd842ee5e47,0x7304ecae0427610fb3,0x4857954e22fcf09d95,0x42ecab421772f63fe2,0xdb45b92a82087da378,0x8a84bb2550568f72a,0x9f302fa4f956950976,0x527c9cd8d4976602bc,0x821f2086a4bb0af043,0x15e0]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 62 670 [0xa26229c3012de899ea,0x22a39532ec17080589,0x4a04b8afaa160c055d,0x998a2e19b2ab572ca9,0x81fa5ab945b79d2ab7,0x9bc69a5b4515694d29,0xf1b2]) (by decide+kernel)
def stopd7_39:=stops 40 [0x6095cbb97f1fe5f47f,0xfc117397e38a0821f7,0xbcc18ff3023f842e72,0x5b92c98b9761ae1da5,0x172ec96421761ae4b2,0x715795ebfa55e57823,0xcafd41da5bf80ed2f9,0xd5457d00ed2dce757f,0xb00842ec4fc3b4b739,0x161087dcc28fec063f,0xa61c7f16108a8fb193,0x8b09773123ff81612f,0xec0a3f93582087585c,0x3bc105f843ecc95115,0x705f8454778c985f84,0xf2bc4042fcaf0bff05,0x1a82fca70b90b]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 30 634 [0x5786a5ebb4b2bc345e,0x154815410c2a902a82,0x365f78586cecef0d1a,0x961c3670aa4]) (by decide+kernel)
def stopd7_40:=stops 40 [0x5787885f95f402fca7,0xe5789f85f94e17e126,0x1257cc585f95ec0e55,0x50877b0285f95e64ac,0x32be6342fcaf0bf32,0x2fce70417e10eb0bf6,0x87786b85f94e1ae08,0x4217e8e210bb98f0bf,0xf5cc1657a39842fe64,0xa22bc355215e69834a,0x2fa64c7f60f5457a39,0xd6111fe6547f12b0d5,0x2fe6645f99717d8447,0x237c3bc574b70ef10b,0x2d06f9839f27cc0778,0x604749e39fd04f8778,0xa5b9d0e825cc1d092e,0x74610]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 42 682 [0x94432ece8c03b45869,0x45309240252ab3a2c3,0xcf6cf6ca1862110ed9,0x2dd76a76f7b1da5e]) (by decide+kernel)
def stopd7_41:=stops 40 [0x127ce8f412e60e8c97,0x74214b7171d04f9817,0x428437cc0208537c5,0xfd1711c5f821712ecc,0x2fc2142f4af0410a38,0xd593fb0214b70cd085,0xf302164f8d5e827cc0,0xe825cc0c892fa042c9,0xe2bba097302ba4b8c8,0x385a86897c4860689c,0xce8bf3363b8688e147,0x93e603f461af33e2fc,0xfd1463982eb27cc13f,0x7fd04f87e8cd06b980,0xe20bac51cfa0bac9f2,0xc65ba3ae827cc23a93,0x93e827cc19393e64e3,1]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 57 635 [0xb7e2f5ade065e7bd76,0x59e9ef5d3b7975a37d,0x95378ed647d6d767b6,0xd05602dd41580b7511,0x7444d3774d1d115445,0xd056211141589b7b37,0x4badfb274b3d2cf4d6,0x2d60ac]) (by decide+kernel)
def stopd7_42:=stops 40 [0xf86f88b86d1811c8de,0xf61be20284fa104da5,0x6f8826d3ec7e437c41,0x21821070df104de798,0xee20db302070a41cc1,0x369be607e441be1be8,0x50a346041379ae6041,0x7e437c42366037c40,0x37a266037c4136a366,0x8df300821b66037c41,0x10e37cc0c046f98056,0x180428cf3048119e60,0x78c44086f182b1086f,0x437cc0618437cc442,0x80828cf3048219e606,0x1ae602f48f301164f9,0x32a4f182430c731206,0xcc0e686b989028c730,0xd27cc05a93c6093431,0x180c]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 159 690 [0x2f97bc0f10d127c012,0x1d5340807cddd41145,0xe4ad69fa6f530b0b51,0x6802efd13bd460d105,0xefd03f9dc7cde55330,0x3e6faa994be5ef3b14,0xfa6f560b1154e9b840,0x642bc9674fca179ea9,0x8c7a264abc4c8d7b52,0xb1d46350850281612,0xfd17a9dbc0130ea413,0xa276aa0aab25d8aa6b,0x3315e50a60ba60aa02,0xd4438130b04999a309,0x6120a84038133698fa,0x754f5782ac26653295,0xba372b52d606ad5e99,0x5883612746aec7744c,0x6322b5822843aea64d,0x35f6df6b]) (by decide+kernel)
def stopd7_43:=stops 40 [0x8c7303851ae603cc8f,0x798d84b98a04b981c2,0x5693e6041c9f3028a4,0xf301264f980f127cc0,0x8c519e63713e6038c9,0xc11a10731b8519e603,0x19a0d711a070a41c90,0xfa070a35f40e686bc8,0x38f413fb3412f43412,0xc4860518849b76827c,0x1c891cfe0a31038524,0xc11c8fe11c8bb4fe1,0x1dc484723b84721c7f,0x32f890c11712611c85,0x4a17c22e0e14930861,0x8414b47f23cda2fcdd,0x10828292e24084144b,0x24084044ac]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 98 514 [0x481651a92174d553d2,0x8136045a2d5d239416,0x4edb128d4f4a6d215f,0x6937652a8b1f5d949a,0x6041e36748a5367410,0xaea10808a53675a859,0x6609e5059827941089,0x344f282cd0184246a1,0x756aad53d3fa95aa0b,0x79afa859c1dd416707,0x91ae1689ae1681ae16,0x5a005a22754167816,0x9879d6a16881690a25,0xf6a1690169879d6a16,0x5aa24656b885a877fe,0x465057605a8117]) (by decide+kernel)
def stopd7_44:=stops 40 [0x3829a12fc10808292b,0x49c744117e0845a149,0x524e0917cbf2430108,0x110fe043765f821038,0xa4b890888112e0c31,0x44c7f0c1110fe11102,0x111051dc484443b844,0x1273f5085f8889f0fe,0x1271d1085f920c3101,0x463f8dd842fc90c101,0x73880972dc630a96f3,0x34a3f886c538c106aa,0x1dc21b0a39c419497d,0x9fc2082451dc211ec5,0x85d8d6842ec27441c6,0x6b6d17f34e08bf47d0,0x7e35a4425d822212ec,0x1ad1c5f8d6cd49]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 107 700 [0x854f282d40a54f28a5,0xe93ca20b540b544f28,0x702d7224a20b58db4e,0xe882d80941a250682d,0x23b1250b0b680b6489,0x2d605bb944747f0b64,0x3442d823c482d723c4,0x2a0b6877aa34482d92,0xfcb4a8f859a17a2c5b,0xdaefd75fd0b6c6fc58,0x6a82cc0b5211311a11,0xce15463446ee44b4a3,0xe5fbfd5f42d502d302,0xf9521453a58d16a2c7,0x5f40552fa02af4b572,0x7a]) (by decide+kernel)
def stopd7_45:=stops 40 [0x7e2420871fac2e08bf,0x5f8e3861843ee6ac21,0x6cbb1c71810fb61908,0xe38e1165dcd68fe118,0x1097e24219a5fcd78f,0x4427e8908d68e3f471,0x212fc6b51fcbf1211c,0x61d2ec4866c4bf47f2,0x14112959118e147382,0x4a4e0ad0a08949c104,0x2dc8942b4bd0438504,0x92ec26ce94b761f09b,0x972dc65ca8cbf1971d,0x3a52dc65ce94bf61f1,0xc65c717e32e10bb197,0x17e08764bb2a31d92f,0x894b76236212dc7647,0x4628f709b9b32fca8d,0x4d88197c1365]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 51 732 [0xf1bef0acc51612a345,0x95fea6fc58b6bde34d,0xca2cb2d52314d960da,0x578d1650717d28a0e2,0xf4b940307514bf4b2d,75]) (by decide+kernel)
def stopd7_46:=stops 40 [0xc26c70a3dc33426cbf,0x6cbfd81365bd009b2d,0x26cbd10709b2f66d42,0x426cbf9b709b2fc2b4,0xc4e10bb0fb3a52de6e,0xc3ec21f61f71021f4,0xbb6291fc607d843ec3,0xc2d4be62b1fc3ec22c,0x60650be0f10fb2ec3e,0x47f0cbda2fcc0c2176,0x89587f029bb2fca2cb,0x416ab0fe0454a5f823,0xd37b10be0c388b0fe0,0x217e7ee10bf191161f,0xc8058a4bf9bf1fc804,0xd0b75812e5b8c62d2d,0xec5654a5fce08fe54a,0xa94516]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 42 733 [0xb746f9edaaff1c6d5e,0x9b815e3af6d2ffe07c,0x85fb9c95abf0b2ab95,0x2975fe5b3100da8884,0x164eaf4a8e5]) (by decide+kernel)
def stopd7_47:=stops 40 [0xf585f4e18fe652b0be,0x6b0be9c71fe7147f2e,0x5617d3963fce48fe25,0x7243082ce79cd1fc82,0xdc28c25cb720b1c28e,0xe08bb0a34857851b62,0xf982842ec3a4217674,0xd25f9c0568fb0e9b45,0xf49761ca7011f61ca1,0x943a4b70e91e92ec10,0x3a481cb70e92072fcb,0x7e1d238bf62f0e92fc,0x38fd30518d2ed70749,0x8e023ece021c7df604,0x751273cbe391021f4b,0x61843ec3ae217c7221,0x64ce043ece0]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 66 736 [0x85475fd7f29d74f156,0xf2019868a60a94eb,0x2fbc2caad5f9652251,0xe94507165979f2f3fc,0xfa556af8be145f038b,0x8ea81b3f73c1b306bf,0xf5076753]) (by decide+kernel)
def stopd7_48:=stops 40 [0xee706043ece9c3a4bb,0x4bb381151f6e820c21,0x7381165db188fe1081,0x30f7907061e6e825cb,0x6187aa40f6187a92ec,0xc6312ec90c1653d497,0xc91c18799c1831a7d9,0x52e890758c39dd362d,0xc0b52f8e0e68799c19,0xfc3ac2d4be3816a5d1,0x70f497e70334bb6331,0xbd83a471fbd870a3dc,0xbbec3851ebd870f49f,0x71e6703a471f6718cc,0xc28e7383851e64f270,0x2e3868eb7490af0eb1,0x1cf05d1cf05f76f05f]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 97 738 [0x7af3cd0601297060e5,0x3ac7b462472e54f5a,0xf4857bd34756b31d24,0x4854548519940e9eaa,0xa9802ae4140999548d,0x567500d2546653e745,0xf58b6ebb7d774c1b07,0xd7c81a4eb596c1f7b5,0x441a4ea5332803aebe,0x91927532a84349d197,0xf334e980648a8328]) (by decide+kernel)
def stopd7_49:=stops 40 [0x2025db1a8feb87a4bf,0x718d4bb5c703a4fb38,0x5d8b7381725db1b8fe,0xe16e107d8b7d470b3d,0xe2254758419c2cc20c,0x8fb38c6e5d9d4aa2bc,0x3b16e70474ba3831aa,0x36167db616f40e1674,0x5ff62072dcb97b16e7,0x25f9d587497e1d2656,0x725b9d58f497e6563d,0xb147b995b1d96e902c,0x47b16e75690657f632,0xa752c7a57ce9f62de7,0xaa3ff60ad2f441fb17,0x78bd35b1ffb1ad97f3,0xed]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 52 546 [0x3941ebe726bde17de,0x4a5b70b88965c19b29,0xc2f03cbe505de05e0,0x8be1698a6cbacda49e,0x22585e26a1789afbc6,0x2e602e802f20d942f]) (by decide+kernel)
def stopd7_50:=stops 40 [0x62f675fb17fd834cbd,0x15a2ca5ef6dc5e871f,0x594bdbc2ca5ecec8fe,0xcbb9db1fdd17797db8,0xe3815a5dcee8fe7041,0xdf1fc3c4e176e84acb,0xd63f9c0932ee7847f9,0x34bb63f1fce10396e7,0x8599729c0e93cc3a46,0x39e6703a481cfb2e53,0xd27d9c2072cce07490,0x52ecdec3a4bb62f381,0x34fb3910634fa18d20,0xed484e0c69f67147c6,0x3dcbb393ca5d9c9e32,0xd9c9e72ece27c97671,0x9fa70ab393d25]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 72 755 [0x499454fffe5a6aa6fa,0x4da2a66654a8c0266d,0xc597e07aa34738d006,0x9caf4be32ab5468fd8,0x57a9ca93e8c9af6a8e,0xf4f9ec0327513dcb4e,0x7de7ca152807c21060,0xe50a326a5409955285,0x31ab547cf94ef3]) (by decide+kernel)
def stopd7_51:=stops 40 [0xb2ed404e1769fe70ab,0x71414b350338599c3e,0xe5d9c9ed2ece4f5976,0x672f176718fcbb393d,0xdc5d9c0e32ece06997,0x31fdd1ae97d3e23f9c,0xe3fcfa8fee8824be9f,0x3fb602707bcfc8ff3e,0x8e0f78919c1fcc2238,0xed9c16e12ee0b70830,0x9fb1fcacef17a91c15,0x89722473dd90491cb7,0x1ee5dac865b8c0f22f,0xa57b229d695fc8bb45,0xe1ffc8bef1c8be5c75,0x4fff22de7f7916]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 61 562 [0xe9251bd0bd0262eb52,0xf63eaef3d8fa3bcf95,0xf818fa08ec97546f7c,0x4d1a30be463e823c02,0x6eeae5a30be4a617c1,0xbe8db0900d5183db3,0xcf02fd02fc02fb25a3,0x5f84b0bec57e82fe02,0x30002ff02d0258]) (by decide+kernel)
def stopd7_52:=stops 40 [0x5bd00f22dcebd91caf,0x3391ee75ea8afe5406,0x5beae45bf21c28f724,0xfd9c8b7a1c8b7083e4,0xc6be3ff235f2fe8147,0xd32f6f722f4547917,0x6f40fc8bf149e45f72,0x2e673b25a22bd92471,0x2e6538b98e14739218,0xe31732bc5cc34cafa0,0x27c914196f20a0cb70,0xb8d8b7b812e5bce283,0x2dcf0cb86d8c9970de,0x71bd3ae0e1483b268e,0xcc9e579eb838db9970,0x48feca288afb890af5,80]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 58 767 [0x32c0333d1308a68fa2,0x8199e842a150d254c2,0x17faa05a27f68826ca,0x744ec53754dd540b40,0x542ae42ca52eed514a,0x9faa30d114fd5348a0,0xbf552b54bbf5441a22,0x12924032c508658a4]) (by decide+kernel)
def stopd7_53:=stops 40 [0x3a83c7fa0d1fe82c7f,0x70da3d70519732e0a3,0xdcdb3c1b770db3c143,0x4f50458204f93d703,0x58f30c70458fb05802,0x2c7982c058fb0c704,0xb1963ec6f41163ec16,0xca163ec5fca163e810,0xca50b1f650b5a3ec35,0x8e0b01ee50b0439f61,0xc5fca1ec18e52d1ee1,0x20879872863943dc31,0x2c07b86b94c07b8638,0x4c07b02163c07b8de8,0x10e7b87294c07b8bf9,0x65e02dc160087994c0,0x37a2fe50fec010e5b8,0xb18f595e0858c21f6,0x50924be044925f]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 98 776 [0x8018781871e0c34483,0x8cd986244a54188818,0x7831419e59a1890189,0x23418a9e0c5097d3a5,0xbe97c2c31625f062a5,0x60c580c500c5497c6c,0x450c5017cc855a5b4b,0xc5434b3a55850c5c9,0x4c3183de871a57a78a,0x2ecf0c31925b062c4b,0x62e27a9615a171a54b,0x728b5ffc18d02c1f58,0xb0c680c608618b9e8]) (by decide+kernel)
def stopd7_54:=stops 40 [0x4087db29942f89247e,0x4a043eca5a087d86b9,0x24852fca043843ec39,0xa3dd2147f2890a5f8,0x9d9942dcec4a16e52d,0xd97e7f650bf047f65f,0x802287b8223d2fc116,0x2fd954a17fb01143de,0x34cfd2829a5f82273,0xc67ca17e08d44bf045,0x932bc5fce24bea111f,0x41251f649328be0e52,0xbb08b945d849428fb2,0xb28bbb52851ee26328,0xb9d8ca2dc2e6517618,0xa728bbb128bb3b3945,0x243251ee8]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 88 724 [0x1fa5f4334bf89e1fa5,0x652165c5d52152bb7a,0x8ad5cb4fbf9ffd2d31,0x869f8767570f0ec18c,0x38757e6787569f6787,0x8c54b69ffaf43c34fc,0x57286367a1cb76cafc,0xf29b29b2ca6c335ffa,0x5618e1e97d8f5361af]) (by decide+kernel)
def stopd7_55:=stops 40 [0x945bea945b8e9428f7,0xc7fd928b7a128b7083,0x5d869ca2f6f4a2f684,0x84eca2f68547f14194,0xf4a2ee85c7f157945e,0x1996592f8132b843ec,0x43ec150d97e0a864bf,0x43ed9741043ec132d8,0xfa056820a4cca1410,0xf304cbe10fa044a61,0xfb3b30410f33b1041,0x821f239608bb661041,0xf842ec90208a12bbc0,0x70208292b487085d8c,0x64b610bb04105284ae,0x3ec2741043e4df4217,0x2ec63c1043ec77c104,0x15482]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 58 796 [0x567e572caad5c39652,0xaad5f5598be159caae,0xff23d2b574954be6b3,0x94d062136534b2c3f2,0x849949152948f5e303,0x19ca68b5728]) (by decide+kernel)
def stopd7_56:=stops 40 [0xd82183087d029810fa,0x459e660e10bb0db085,0xcc63b826632dc35c10,0x2620ad1e61af6011f6,0xee7142823bd996d16e,0xbc2e415a3ec15a0c53,0x24f6015a3ee7043da3,0x6e0ad0a5093ce05685,0xa3dc27415a3d496ed1,0xcb47f291822fc77c15,0x6dda2fc10c1da3f814,0x20c50933e4f02b47d8,0x2c314eb0410e18a758,0xa57872820c53ac3943,0x3b51bc32ced4af0476,0x2253a1d3f831424cbb,0x72d8047d822534c7f0,0xd421caf0b90410e758,0x410e7d95a820873ece,0x580]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 66 798 [0xa667f33c7cb294df5e,0x89594baad462e1f81c,0x8336507f255ea992e,0x804822a07d2887ca13,0x70fc2e1cb0fd3b57a5,0xe3170e5c72affeb231,0x578d5]) (by decide+kernel)
def stopd7_57:=stops 40 [0xcf020873ac36c21caf,0xbd99c21caf4890872b,0x395e7821cab0c90872,0xc023ed858047d89a84,0xd80428fbb00a31f64a,0xec0421a7bd00421a7b,0x3f4534434bfa1f045f,0x4ef054425f820d310d,0x9b16e30534b79c082f,0x602987f121809424e0,0x2dcf0c047d822992fc,0x1493ce0f3047782345,0x45f821c29424f3810e,0x831c7f029838fe3810,0xc90438fd0db1c5f821,0xbf289045f9e0438fb0,0x3822ec124597e29a98,0xedc874bb0443a5da3]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 87 802 [0x6f1f583a7c668b2f03,0xd62c1a7f2c3253dafa,0x9f864a795a7e9fd955,0x22d43e4327258a1930,0x362c167283290c1941,0xd3de6eae6d7eabc8b5,0x8f0a19501940195122,0x4e7bac517d22d0b0c9,0x6582b0cac979168586,0xd619501970196922d0,0x71d61961d619681959,0xd2ca6943253c19]) (by decide+kernel)
def stopd7_58:=stops 40 [0xe88c534bf0429aa0ef,0x9f229aa0afa2514d2f,0x823bc133497778110e,0xa82bc67c1283be70cf,0x829828ee046465d8cf,0xe5d8221f2ecf021475,0x2ec274110f9f24b643,0xc79cbb043ce5d8266b,0x1c3dcbb0db3672fc36,0xe5626de5f024692ecc,0xd8c998d95e4830e21e,0x885b921910f736d885,0x42f689c7f083885bea,0x17613b10bda291fef4,0xbb3d10bba2b1fc69e2,0x424f38a1c21decda10,0xc34e18610f32418611,0x1873021f]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 91 815 [0x94b5540d4a6b84a1ab,0x4945ffa1fe53138938,0x31045c0804c24a22e8,0x959f2b3d19b29b29a5,0x662cea6a072e8cd67e,0xabd78a3f037b44d79d,0xe0e94a9528db228eab,0x2b3f3306ccec0140fd,0x5d73e78a17d4a541b4,0x85f920fcd67678a673,0x11cd0b10f]) (by decide+kernel)
def stopd7_59:=stops 40 [0xe8b4217e18630610fe,0xcf088843acf061843e,0x93ce0bd08779e1112a,0xfe193021fc4860450,0x21f653210bf183061,0xc224597e51210bf3c3,0x9fa396a0af1cba2f2f,0xa3b8e55415f78214d,0x10e0cfd3c1051d7302,0xdb2ec27496c21f213a,0xee4bb9814210fa2a90,0xbae2ff2fc212297610,0x8b8ff402c4b7d41625,0x97de022cbe3c1625da,0x59762021165d996845,0x378fe13e1165d89484,0xec60c22cbe981165f3,0x1fe17a579e08b2]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 79 818 [0xa0fd1cd0b2062b818b,0x1150b10c294907d7e7,0x3419bac4542c03d7d7,0xfdd178c05445a23f83,0xcbcce53657d68e9306,0xbccf359f8433cd4bec,0xc55ffc5854b3dd0b2d,0x7c2f85c68d9e5d98ac,0x11e3f331]) (by decide+kernel)
def stopd7_60:=stops 40 [0xf1270bd2f82e42f4af,0xae0bd0952fc2f424ca,0x7a5786485e95f302f4,0x9a85e95e782f4ab3c1,0xd1884b96e12e6ae5b8,0xbd1a84b96e12f4665b,0x5bd1c84b96e12f46e5,0xe5bd1e84b96e12f476,0x4a5bd2084b96e12f47,0x12e5bd2184b96e12ea,0x84b84c96f0825cb740,0x2dc25d416e26e12e5b,0x19ccb79041a5b8c671,0xc633a96f2060479ce3,0xc477345e25bb3b8c2d,0x7829f3f8d0c1273f0b,0xe720d445f8968c2fc6,0x166d8b724305d4]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 96 806 [0x142cbd55e39a1bddcd,0xbd7acd7ba866614dd5,0x66e4d8b605066814,0xa19c85054d952fa867,0xcbcb8bcb90d44fd4be,0x9d10e19415f75e618b,0x867654350e5d1cbf21,0x3e033d25d1cb86784b,0x18680728c33c033f03,0xe434001c33f01c33f1,0x2d36e574660d080d04,0x2101d6a2e3f5d14343,0x2b868873f43450c1a]) (by decide+kernel)
def stopd7_61:=stops 40 [0xee4827c61ee319e4b7,0x1322e41a989f256061,0x6c98b7289185b92843,0x243049cf6243059cf6,0x24305dce72465e30e7,0x2fd03629c942403123,0x4a9ee48834b720da45,0x479ce4860479ce4860,0xc3612de1362dd9ec60,0xdb04c96e4a10c50838,0xe4b76ca125bb61cd2d,0xb63fd2ddb52396ed88,0x87392182f273b65053,0xa7f0c983467f1217b1,0x27d8c981427f0c9861,0x36cfb3ccde5d9e1814,0xa54bb3c303dcfb3c30,0x3bb0972df717896f60]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 182 838 [0xd65d6ad5def10d5df9,0x209af2aeb4884b5247,0xe97f5710f5aba06f2a,0xd759852d7aca34a2b8,0x8ece904d5a3bc17485,0x1554cd6a21d79eb7b9,0x2a7aa7ea2a7692960c,0x7028157fa4a12167fa,0xc0dddce1a8a8a4261e,0xebf48cda32b8ba8075,0xc7e5a519b474d22942,0xa45285fb1f995c52a0,0xbe3f6266d6a6bc68cf,0x656229185c06b5e4c4,0x8bd185bf15029d543d,0xd403a887560b28c794,0x4b95b6f6b6adb7baf6,0x21654a7beb5dfac52b,0x1718be9569efaefd7e,0x4d1eb1681a169e3eeb,0x9707365e7d2650b]) (by decide+kernel)
def stopd7_62:=stops 40 [0xb09f1312ec60425cb7,0x977084c531b7604c4b,0xb96e91a12e5b89884a,0x8b7097357687ba4784,0x47b439c83da16e9223,0x7329545fa48a627c70,0x23f85a84997fa82d4b,0x3c16a5d86485a97ea3,0xb0b90cd2ec334314bb,0x832f8336617d60334b,0xc90cd2fd9f47f0cd1,0x5707984a97e78334bb,0x79956783ccaf0f398,0xe72271c5f9079a2fcf,0x51ee38e5cbf1751c28,0x8a39e10e149917b038,0xe149198a8e2fc70bb,0x28e3851cf090]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 72 829 [0xbe03a32979717f2397,0x5d9ec8c340289a0086,0x5afac5854355b7c2d9,0x5ffc2c5f63d57ff4b7,0x14462eeb8c68945ee3,0x3e307eb9e283601ecf,0x92759a1a301a210ed0,0x226a96c1a596b57586,0x9ef5ab7e2ebd67434c,14]) (by decide+kernel)
def stopd7_63:=stops 40 [0x720fa4b2fc83e924bf,0x16e3825451ee41e28b,0x7f39c70478a39cef47,0x1cf0870a50838e08f6,0xe14734c1c28e76c294,0x3c3851c67870a39e60,0x17b1c28e71791c28e7,0x9814238fe9834638fe,0xe3f470f397e38cc4bf,0xd0c91c6627e8648d18,0x2470f39fa1921b638f,0x9e0a11c7d9e67d2ec3,0x8e7ae34679e0db1c7d,0x95f49a3f2e345aa67,0x24b4857854a42bcd17,0x5eb8d1a59d69040caf,0xcce57945a42bcd5279,0xb4086297619690af34,0x4818a57]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 113 865 [0x21197771481eacad75,0x1d41f8356d03f86ada,0x89e91aad4eb7ebf8b6,0xb8ea5b628a26fc5b31,0xc588e9ac4eb7e2b68d,0xa56e3a96d88e91ba6f,0x98a5630ebcdc875a0e,0x5cbe36d298568b3775,0x37166eef9990b8fc6f,0x53f65d6920f5b84c2,0xf94b49beeca46f230a,0x195215d641a4293f75,0x969a469]) (by decide+kernel)
def stopd7_64:=stops 40 [0xcffd71a33c27c314bb,0x4cafa511dd71a40133,0xa42c52bcb0d215e6a9,0x29ce44e88af12d3457,0x354ae57d2a8be6910d,0xa2bc935215e5e690af,0x5ee90af485ea57d2c9,0x6862521de6920aa9de,0x687ed21de6920dc9de,0x3166921ce6923419de,0x682ad21ce682ad21de,0x257a03a42bd20aa95e,0x20dc95e31290af4881,0xa748d06578fda42bd,0x55a429c2ad215e3169,0x95e5b290af48816578,0x524857a07a42bd2206]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 179 887 [0xfc8044228bca7adea3,0x968af0a074f20e40f2,0x7848c6bfc09389632b,0x71e45e5bf6fe834e51,0x32187616ff03e12312,0x4291e35f644130a054,0xfa49dc94257742a4f2,0x8195374b93797d986d,0x9d4291ff46ff092443,0x92169d280d1d547fd6,0x499b9186b2abba9d27,0x745b09219449ada9c2,0x8988f3ae55d6fe190b,0xc98502e18090891897,0xcb9146fcad57dbb7f,0x112712d12f1e75dabb,0x3da4a526186e16ff92,0x2ae8b9a3128fea44eb,0xd04a825ca34a499a,0x3a12d097258b52720a,0x1788a8c0]) (by decide+kernel)
def stopd7_65:=stops 40 [0xd215e90264af8490af,0x57ae2272bd27c2bc6b,0x14af5c68694e75c3ba,0x27a5b2fc89d313e69a,0xf786872d889d24caf2,0x7c1745f3e0bef14ba5,0x7d0bc2637ac782f8be,0x11e57781a52dbc04a9,0xed71df95fe05a4aef0,0xe5bc21014c6dd81012,0x725d8808d2966202d0,0x5ca636ec05c97613e1,0xa85a4a70b90952ee10,0xa53ea1d72df523d96f,0xfaac16fa827cb7d42e,0x396da859cb6d50931a,0x6a0952df509]
set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 62 945 [0xdc317025ca380e0529,0xf20838841c8420e6e,0xfdb46f0ec283839b37,0xf2a2edfeed6ea6a8b0,0x6dddf6dc9f95dcb0fa,0xcb472fbc8eefe153ff,17]) (by decide+kernel)
def stopd7_66:=stops 40 [0x13e5bea08f29e97c77,0xe12635c20ec16e106,0x20c49cb60831672d82,0xc20c23ca70830952dc,0xa8e712d5457a4aa22b,0x9519e782a8af4434a,0x8dfaa2bd255313e363,0x525d95a8949774c23b,0xad4b7211a108d7b02,0x53a23652de809696f4,0x42c16f4142ca7a02d2,0x8ef40254b7a10931af,0xf4298ca7a011e539b2,0x2dcad7616e4230b61a,0x16c4c6bd8d85b896ec,0x4a96f4ca3bec0932de,0x6c08f29f60]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 53 946 [0x2232b76b6e5db466a3,0xc230ed4970ee800877,0x549f877627fd7ef076,0xb4d7587760b9ad75e8,0x2a4ff50ef00ef0727e,0xf9b4ff35ad0a93fd74,0xcd66b5d7a156b36ad3,0xc7ce8557]) (by decide+kernel)
def stopd7_67:=stops 40 [0x73dc4d7616fb08a4b7,0xf12d444767b95aa2a6,0xbfa6b12d2dc4b69a4b,0x4af12d23b2dc4b48ec,0xd1288b7a6d1dc4b477,0xa88af3c34457b448ee,0xfee1752bef0ba95e78,0x4fd3889793e25f4de4,0xe4fd3a89793e25f4e6,0xf64fd3c89793e25f4e,0x25e4fd3e89793e25f4,0x7c4be313e484bc9f60,0x64ff00b3bc6e8978a2,0x1fd25c2cef1bad1616,0x4f96e93213e80eba7f,0x98f97e13f5065bd408,0xfb4896ed1ed1a5ba4d,0x5274af09f31f147b98,0x126]
set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 77 889 [0xb7e50b7e50a5ec22b5,0xf4ebc2683ba0037e50,0xc1c3b6050ef447370e,0xc328e83afba83e3868,0xfd60d1e387760fa877,0x3c7877e328c6e4fc60,0x8003ebd78fab69e83e,0xc357070f0497ebf787,0x10c3c2218a2e1a3d51,0x7867bafc1e1]) (by decide+kernel)
def stopd7_68:=stops 40 [0x7a8709f2dc27ea14be,0x7f3c16932bea2427cb,0xc27c504bba8d1fea2c,0xcd27da54b731d3212f,0xf73216972dd27ec523,0x896f51f60b72560c84,0x2a4cbe4a34a12bec54,0xdfb4c95e9476101d76,0x97760adcbbb058e5d9,0x2eea5c7fa951fec049,0x36989fb03c25dd8141,0x989f289844fd4c8fed,0xb397d0850531b66c2,0xbcbc24e5f6e1672faf,0x4e5f0f689397d7849c,0xc1452b9a746a4bbdc2,0x2a6c7f3c28a55c]
set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 44 963 [0x3aea5ef432c68d1c3,0xa5ef6a9537e17d7e34,0xf03f1be37c68071f59,0xb34aae8d5fdc5df63e,9]) (by decide+kernel)
def stopd7_69:=stops 40 [0x70f115d2dc3c442cbf,0x9f13d0f127c57424cb,0xc294bea9d1f84f424c,0x112fd4347fa9f1fda7,0x12b2f84ac944be0f14,0x84be6a11f5a847f0cb,0x4acbe12baa32f84aea,0xea9c776a30932dea94,0xb8481a94db30b2c92d,0xab1feaa47f8480274d,0x6a728d2deab4254bfa,0x209528d3dc6fca34bf,0x9998ee97e666d525b9,0xbd5784a97e37e6665f,0x9aac774af333095147,0xdeacc254b7ab10952f,0x3dc6fd04cafab50952,0x1ab4254b76ad1bf095]
set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 43 586 [0x1c1e3048cb1f5d8ad6,0xe4d53afc3c721f83c6,0x287924b73e85061e40,0xc3c9193a961e581e50,0x72ca1e612c3ca258b2,0x1cfa0f380f300f349]) (by decide+kernel)
def stopd7_70:=stops 40 [0x534f2dc6fc254d3cf7,0x7f3630952feadc7f09,0x4254bf1410952ecd8c,0xf5abcb7abb0952feae,0xe1a611e57de08f2bce,0x4afdc11e5787184795,0x3ca7abd08f2b9ac477,0x24cafac108f29eafc2,0x423ca7ac308f29cf0d,0x2423cafac708f2beb1,0xb3423cafacb08f2beb,0xfad11fd4b47facf1fe,0x23eb5c7fad51feb4c7,0x269b997d5b23fb59a8,0xa5dd6d8fed6a5365f2,0x6b927d25dadc9fbd5b,0xae11feb7c7f6bb]
set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 34 974 [0xfa261175ead46b15a2,0x7af6c81efaac568c3,0x78bd127e0c1efbabb8,0x2fc0129403294a2a34,1]) (by decide+kernel)
def stopd7_71:=stops 40 [0xfeb9c7fae51feb8c7b,0xa28ee9834628eeae91,0x228eb9814228ee9861,0xe28eb3c1b628eb3c14,0x294af3c50228e33c1e,0x5afcafaeb1692b9af5,0xf11febbc7faed1fcf1,0x2f8fc6617d31054bea,0x54cb6982465f0c3cc,0x66a6625f8d199a97f3,0x397e1b666a5fd798fe,0x7a97e192a225f99a8f,0xfcf0c397f5ee3f864d,0xb047f3c2a65b9e1232,0x3c30e1427d9e1db2dd,0xcf0508919f67861cbb,0x4193c142799e1232e]
set_option maxHeartbeats 0 in
theorem stopl7_71:stopL7 stopd7_71:=stopg7 (stoph 153 979 [0xff8c70cabb8a43fcbe,0x712869ea451fe9aa21,0x24c5d257da262a852e,0xa2214d5944c7d0a5de,0xfa709184985ac78a5e,0x96ac3532745515206a,0x45fb3a62fa5fa500ed,0xbcdb15a8533b118eef,0x5d50becd6ac423a3d0,0x1d61542ea1571d5bc3,0xa5b4b825585e095d57,0xbc5fb317deb78d162f,0x50be6782578507ebd2,0x359c515d549d42bdba,0x3b450bfece2b22af1b,0xec8abc37bd5d755ed7,0x78dbaae2b56a2c3e93,0x9c419007d88d0babd1,0x4d8a8170f8]) (by decide+kernel)
def stopd7_72:=stops 28 [0x508a99e67828454cfb,0xe0a1f4759e1532ccf0,0x85087b9763421425d9,0xc97679b04bb3d5f25d,0xc3dcbb3c82e5d87b9d,0x10e759e0db3673ec36,0xc32ec68436cbb3c1b6,0x67abecbb3cd865d1e6,0xcf33ca5e5d87b92297,0xcf0ed87b9f75fa783d,0xb3c3b6599e1db0f73c,0xe8f362976784443dce,0xbfcbb3ca625d9e6c52,0x7a]
set_option maxHeartbeats 0 in
theorem stopl7_72:stopL7 stopd7_72:=stopg7 (stoph 143 986 [0x3ed293af15255362bd,0x3d6a2c3ee03e903e60,0xa3bf60f4287de19558,0x9e87dc07d407ce7afa,0xd1a83eb186a0fc0326,0xd5e612b2ba0fc00fbc,0x9963b4645330fb0f5b,0x998d07e23317ccfccd,0x9e0fc80f78cb6bc1ee,0x1fa02c3f33c1ef81f9,0xfb01fa93ed07e230f4,0x4f57b2cac5abc1fa01,0x1ebd4f50df2cac5abd,0x6a17d3d5783f6316ad,0xb17c1f099fd6474cf1,0xc45c542c3f803f705e,0x18b5330fe4b8a85f07,0x6456bae562d5ea61fd,0xfdcebf6d75adc5476,0xdd45d72b16af030fe4,0xafb5175caf0df53bf2,0xd7c1f19]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0 ++ stopd7_1) ++ (stopd7_2 ++ stopd7_3)) ++ ((stopd7_4 ++ stopd7_5) ++ (stopd7_6 ++ (stopd7_7 ++ stopd7_8)))) ++ (((stopd7_9 ++ stopd7_10) ++ (stopd7_11 ++ stopd7_12)) ++ ((stopd7_13 ++ stopd7_14) ++ (stopd7_15 ++ (stopd7_16 ++ stopd7_17))))) ++ ((((stopd7_18 ++ stopd7_19) ++ (stopd7_20 ++ stopd7_21)) ++ ((stopd7_22 ++ stopd7_23) ++ (stopd7_24 ++ (stopd7_25 ++ stopd7_26)))) ++ (((stopd7_27 ++ stopd7_28) ++ (stopd7_29 ++ stopd7_30)) ++ ((stopd7_31 ++ stopd7_32) ++ (stopd7_33 ++ (stopd7_34 ++ stopd7_35)))))) ++ (((((stopd7_36 ++ stopd7_37) ++ (stopd7_38 ++ stopd7_39)) ++ ((stopd7_40 ++ stopd7_41) ++ (stopd7_42 ++ (stopd7_43 ++ stopd7_44)))) ++ (((stopd7_45 ++ stopd7_46) ++ (stopd7_47 ++ stopd7_48)) ++ ((stopd7_49 ++ stopd7_50) ++ (stopd7_51 ++ (stopd7_52 ++ stopd7_53))))) ++ ((((stopd7_54 ++ stopd7_55) ++ (stopd7_56 ++ stopd7_57)) ++ ((stopd7_58 ++ stopd7_59) ++ (stopd7_60 ++ (stopd7_61 ++ stopd7_62)))) ++ (((stopd7_63 ++ stopd7_64) ++ (stopd7_65 ++ (stopd7_66 ++ stopd7_67))) ++ ((stopd7_68 ++ stopd7_69) ++ (stopd7_70 ++ (stopd7_71 ++ stopd7_72)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_0 stopl7_1) (LevelN_append stopl7_2 stopl7_3)) (LevelN_append (LevelN_append stopl7_4 stopl7_5) (LevelN_append stopl7_6 (LevelN_append stopl7_7 stopl7_8)))) (LevelN_append (LevelN_append (LevelN_append stopl7_9 stopl7_10) (LevelN_append stopl7_11 stopl7_12)) (LevelN_append (LevelN_append stopl7_13 stopl7_14) (LevelN_append stopl7_15 (LevelN_append stopl7_16 stopl7_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_18 stopl7_19) (LevelN_append stopl7_20 stopl7_21)) (LevelN_append (LevelN_append stopl7_22 stopl7_23) (LevelN_append stopl7_24 (LevelN_append stopl7_25 stopl7_26)))) (LevelN_append (LevelN_append (LevelN_append stopl7_27 stopl7_28) (LevelN_append stopl7_29 stopl7_30)) (LevelN_append (LevelN_append stopl7_31 stopl7_32) (LevelN_append stopl7_33 (LevelN_append stopl7_34 stopl7_35)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_36 stopl7_37) (LevelN_append stopl7_38 stopl7_39)) (LevelN_append (LevelN_append stopl7_40 stopl7_41) (LevelN_append stopl7_42 (LevelN_append stopl7_43 stopl7_44)))) (LevelN_append (LevelN_append (LevelN_append stopl7_45 stopl7_46) (LevelN_append stopl7_47 stopl7_48)) (LevelN_append (LevelN_append stopl7_49 stopl7_50) (LevelN_append stopl7_51 (LevelN_append stopl7_52 stopl7_53))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_54 stopl7_55) (LevelN_append stopl7_56 stopl7_57)) (LevelN_append (LevelN_append stopl7_58 stopl7_59) (LevelN_append stopl7_60 (LevelN_append stopl7_61 stopl7_62)))) (LevelN_append (LevelN_append (LevelN_append stopl7_63 stopl7_64) (LevelN_append stopl7_65 (LevelN_append stopl7_66 stopl7_67))) (LevelN_append (LevelN_append stopl7_68 stopl7_69) (LevelN_append stopl7_70 (LevelN_append stopl7_71 stopl7_72)))))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:2908=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 354 354 2908 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=2908) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0xc017e4ba00bfa800bf,0x5f848902fcb102fc43,0x80103fd800207fd620,0xf002028ff004231fe4,0x2c40fe10f005f54005,0x3e207f04880207f00,0xc02b103f829c0103f8,0xfea40081fc4560081f,0x87f200040fe0040234,0x103f80100993f8010c,0x2118fe240081fcc00,0x833c0103f8010147f0,0xfe9c0081fc0087c3f,0x7c40517e21e3f8020a,0x812f4004097e0251,0x16e18e00b70c7005f8,0xb197e030]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 351 354 [0xeda474662d4323b2a5,0xf96db43f297ea2d58,0x9eb45fd007c76d58df,0xcada2f6979eecba7e9,0xd99975b5fbdfbb13c8,0x5a51766ce3128a5b0b,0x69865623be91c7f0f9,0x4b3292527ad2a986e4,0x9ff4f552a0b91a4c1a,0xe21211b27c0d03e14f,0xcab2464d127c694152,0x5aed5232ab5e430eee,0x3f1a14cd04cca2b1b1,0x6d3da095893eca8394,0x89ea83a04a5cdf57e6,0xd50e9f95474ccea80d,0xf8bc51ea9b286ef119,0xc8eca2f24d1aa70c9e,0x7a0d530288d5a6ba70,0xfbcd7a65557211b143,0xbc3f40536ba46bd1c8,0xcaa6ed432b14baac92,0xcb9bd46f8a44acaf36,0x928968bd451575baac,0x91c4c8a49bd52f01b0,0x2ca5ce4a2f320c92ad,0x7aa227fd3d548e5a87,0x4eaa4968bc0d366495,0x2e5e36592a88514bd8,0x928aac837aba289533,0xb23a515f55ec2caed0,0xf64839265c3392952,0xb8a5ed9fcad67251b3,0x8d4a2745b442895596,0xb0ba2b40e77da61636,0xd28906ad4854ca92fa,0x25bdb4b66c90749a94]) (by decide+kernel)
def stopd8_1:=stops 40 [0x1f17e12250bf2858bb,0x42fca562fc29ca17e5,0xa2c3fbf00287f1159,0xf802810fb7400a1fc0,0xa1fe00a0e3fe400287,0x287f802888ff5c00,0xf005231fe480143fd8,0x7f86780287f802828f,0x141ff380143fc014f8,0x7a50204bf2928be005,0x7285b863942fca0409,0x602dca602fc31c770c,0x197e37a50bf6c71fca,0x7d60250bf1631fca0b,0x7e50217651617c20a1,0x120a17e30a1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 440 420 [0xda80da00d985637d2f,0xdc80dc00e0db80db00,0x3ace2f6160dd80dd00,0x4b2a5c3d96c3cb06f0,0xd450698406ac2c1fbf,0x93f9a0df0965037a1d,0xfdfac557454deac0df,0x71b9fdae5838020948,0xd59607170e8e8250b0,0xd76e2d1cb0704dbba0,0x501a0e112a3b3d93e3,0xe200e188ee83584b83,0x35035273a3f038a4a0,0x1bd01b312aaba0d686,0x62e835c6b835453efc,0x9f17540e400c1c701c,0x7c037811d546341c91,0xe502ead18382038003,0xa17069c560e580da00,0x6c20f40d78ac1b5127,0x1ce21c1cd01cc25b03,0x17860db80d80ac1cf0,0x961760cff6074006e0,0x992a0d40e900dc80e8,0x6e817872f7f637c0e,0x1bb05d420ea960750,0x82c1d62c2e811fc1bf,0x308bc31760760960eb,0xa05f3c1d92ccbd06c4,0x6c0ed9b66fa52ee81d,0x3b85930a160d90419,0x3be03bc4b860ee8715,0x2138a91a3cbc1c58,0xb3f83c45ac8e0f080f,0x85596c383c84b078c3,0x794fbb7e7f9e60f108,0x7901b960f30885330,0xe6b0b3a88503ad079c,0xac2c1fbf4b6a5c3db6,0x6d03d01dd4507884b6,0x1eb27f07a8960f489,0x4b44281e22c0e2c1ec,0x83dc03da25b53f83d4,0x41ef054b681e02d4c5,0x83e225b4cc1f0100ad,0xe664da81c1f301f225,0x7eb1d5d1538ab32ae3,0x6e7f6b960fa082d23f,0xe581c5cb47b77e0e2c,0x9285cb07d42aeb183d,0x76c7aedc5a3eb07d84,0xb89d513b29d573646f,0xd14fbf07e45a0fc00f,0xff00fe80fe00fd80f,0xf29ce0d98cec0ff88e,0x95d13f7e0f800f400,0x9d2ba47df84024a100,0x8c07847783ba791e1c,0x7d007c407a4079807,0x404040003ee2307d4,0x4d6945840a04080406,0xbc1f82c8e8f9fe67f3,0x38b41b5f7f3f840c4,0x204107307a806d0561,0x21ce841]) (by decide+kernel)
def stopd8_2:=stops 40 [0x3450bf2838bf28d0bf,0x2888bf28a8bf5c50bf,0x6050bf2898bfe050bf,0x2828bf2918bf2450bf,0x8a17e53e17e19e50bf,0x7e00b0609fc51417f3,0x6e25f8042f2fcdac01,0xfc424b17e5fa00bf00,0x25f848962fc2440163,0xbe2c5f807c58ff2c38,0xbf0a70058ff0a92c5f,0xb163fcb0e197e14e58,0x2fc8acb17f58b17e02,0x163ebf002c7f164a7,0x2cb0fe1000b1fc18,0x1d002c7f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 448 522 [0xf632a1edcd194bf9cb,0xeaac46d5838b6befe7,0x9dd7ef3cfcfe64d159,0x3294feb61d8ca90918,0x59faad15652f46d5d7,0xeddfdd72a8d4794b11,0xe2c1c6e7f5baa1d1c6,0xa5e6da5476b62ea5f7,0xc56e2f28fbf29fc86c,0x91560e2d30e9efc1cc,0x2d1c3dd7469b0a411b,0xf6949d1998bde3d76e,0x4f8f5db9a8fbf9fcb9,0xe4e3acff62b9186662,0x551b916f13a2e7f970,0x5908948a39b89d4d85,0x230ec8fdf9d97a61ca,0x65c3d8522d1d7ecff8,0x9689e88abe3822f227,0x767f28729656d59908,0xac4f8c566750479f66,0x173f9d28797cf27efc,0x322ee93ed5d73acb87,0xd66db65ec0d117e9f0,0x35ae66dea6b59733f8,0x1d11be9bb32f4a5e6d,0x2ca85ed2ca9b5b734c,0xa3ac250b9b650f9afa,0x2359fcb595a24fa4b2,0x686d9d5bc6d9b3ab53,0x46a7edafd1588a709b,0x6c745b5b7f44c45367,0x969b4fc4c651adbd12,0xb8942d8df739b6b73c,0x12ad75efa6469af026,0x91a26b3593a2e71b27,0x9544c9d11a56174c6d,0xd306bcded1b665ea9b,0xeeedfd9b629172abec,0x6a526153d8b297a7f9,0x99ba34ac54f9ea8366,0xecb9739af15336b746,0xf667c6da5e95a5ce0e,0x4a5290694f3e426a3c,0x5228d8ec4bf7928ade,0x4fb9c93ce9fa6562f1,0x1f756ebbd586c1e49f,0x3c46d745dba28a99d8,0x93ce54c1ca0f7a29ad,0x4be]) (by decide+kernel)
def stopd8_3:=stops 40 [0x3fc1002c7d802ce0fe,0x58ff005871ff20016,0xc00163fc016447fae0,0x7f802d18ff2400b1fe,0xc3fc33c0163fc01614,0x2ca0ff9c00b1fe00b7,0x7e59504bf2c1825f80,0x12c5f9642f2fcdacb1,0xc5f9b88fe58dc4bf43,0xbf4b17e59514bf5432,0x8297f60658bf2fd1fc,0xb2ff1162fc3162ecb5,0x5f882c5f082c5f960b,0xf0458bb2cb0be2c112,0xf2cd0bf9058bf1858b,0x3458bf2c38b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 365 571 [0x8cbf4bc8ef81e0f9f6,0x28df2b476a6501c092,0xe95f9bea090c096422,0x48a10d4cf52b091021,0xb6793e12d069bee7b0,0x309186b2169584b804,0xf091c666ac12e84254,0x510248025e083a37de,0x2a87cee7d7825f39c2,0x9034ae1301e3424908,0x2fc0d74a09480928c0,0x72e2fc131012581308,0xce78b37cf5a5a09300,0x34df73d913a0934098,0x12702eeb635ce1321e,0xecdcfa6668daaf38f4,0xf44226f9e0a5aaa5d3,0x531599a099471299b9,0xcd3c14ccd04ca1ae25,0xf84cc78e928f3b7d4c,0x9cef050a1330ccd1a5,0xd03c14d6e7d3334133,0x4d233409a9f73e8184,0x7d3c141348297fd6c8,0x31636ccd1bce1350e,0x94cc1b3350109ace7f,0xfa672a984d8358bcb3,0xf359f599e0a09b035c,0x183e99a13685fa275c,0x4cd581e5ffadceaf88,0x881380d61378361370,0x7213ee8d33fbd65a13,0xf4dd2af5a9ad251342,0x674abd60784e62d353,0xd684ea04e832e8517f,0x4a8278027702762983,0xc027b1d0a09e809e47,0x955827f027e027d027,0xcc8aa70e9d2ae7a6e,0x11c3a0a0007ba14134,0x86cbfc0f7428282028,0xa0009e0942842c141,0x70a200a1c0a180a14,0x14601458145014489f,0xf3cfadb354635a3a16,0x4f204dc178db9c6c1,0x28d16b5ba14cd50502,0xc4f9d979a1471e2268,0x9fb37f4779d9cd0a3,0xab7b16d6e853354148,0x79f66aa7f2229bfa4f,0x27a1bfa09bc3bafde,0x9cd0a4466a96a7c282,15]) (by decide+kernel)
def stopd8_4:=stops 40 [0x2c88bf2ca8bf5c58bf,0x6058bf2c98bfe058bf,0x2c28bf2d18bf2458bf,0x8b17e5be17e19e58bf,0x32fc005897c59417f3,0x151cbf003e65e801f,0xbf0911092dc058397e,0x1fdf800849fc21358,0x49fc0042561fc00426,0x11feb800849fee8008,0x41ff3800849fe00425,0x1fc123f801fc00425,0x1fc1220201fc12218,0x1fc1220161fc12220,0x1fe12201c1fce8244,0x1ee1220021fe12208,0x1fe12201a1ee12230,0x24447c]
set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 334 438 [0x17574a462858724fab,0x9fe71b08c8b2934138,0x160c6d13a46282923c,0x1498366846a5b9d49a,0x9ae453ca8185282274,0x4a92f4fddf4bc27114,0x575a27b1614b814b01,0x4f603dec1eacd3f7,0x8a5047c33078be7853,0xe783bbafde7b5a954,0x5a353e1449af8d209f,0xe85341a14c9e23a2d1,0x28d028a39c29b027d0,0xd4ca3a14e89f0a7034,0x53517a0a2cd4829e39,0x27e08e853e4bcd4ff8,0x4205406a2c291028c0,0xc2a402a313e1510685,0x309fc3bcf8b3a8c573,0xa714ea0a980a94c62b,0x628e855027cde783c2,0x100ab0bf2ccd4ff8d4,0x34508985b542aa02a9,0xb0558055603f900a17,0x45ec6db9fd6171746e,0xde8bda5b360ab4b531,0xf68b9a1578157165b2,0x776185604b2ed372c1,0xfd4a1599e0ac80ac44,0xab447e0ad096e98d4a,0xbbaf4eee113974dda0,0x61500a0adc0ad80ad4,0xc14ee8050b85704bcb,0xd165bd42b92ccbd0aa,0xab096d77db37dae15,0x3a72d4bd82bc02bb05,0x2be0ec39a15e811416,0xc002bf2c698d563968,0xc0b08fb0b045b1f642,0x10d7b4a6ed58e5a0b0,0x7b2aced0b14396a50b,0x6bc2f667f04526dbb0,0xbcbe0af467234e5a4f,0x8b5058c0580591f268,0x585e5ed1736c]) (by decide+kernel)
def stopd8_5:=stops 40 [0xee122c001eea7a00bf,0xb2fd4cc017e1220051,0x12388b7091005f8041,0x200be091185b8ca8fe,0xf857802f42bc017e30,0xe096ea9e00bfb09005,0x1c13fbf001c13f9f0,0x1c13f802c1c13f804,0x292fc2bc7f1811fdd0,0xe152f8bf277005f804,0xbf0159f1fe14e01f1f,0xf8fe22b00f8ffacf8,0x1f403f83007c7f7e0,0x7f007cb0fe1001f1fc,0x1f1fe01f383f9d007c,0x3e687b807c10ff040,0x5c01f1fe6803e3fc]
set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 307 554 [0xd0b967563a53fb295e,0x821655b45cb2a36c59,0xd65c2858e163458d05,0xb6d17b058416145857,0x6b7260717da696c2ee,0x3ab65c3542c902c81c,0xeecb7cff2d7d18db6d,0x81cefb599a83696f76,0xbcf63bed66a8d5b235,0x2af05ecc8594596833,0xc1cefb4d0b28676c28,0xd0b340b30461658b72,0xd5b951adca16708d6c,0xf367465bb05a0059e7,0x282d1218a4d9d53bae,0x73d0b482c6850b1c6d,0xda5f416a0169858d5d,0xd560b1c0b4836ef5b4,0x62a0b58bbb7d85aa29,0x416b8b6ec59bfb58a9,0xb87aff6c0ec85b02c5,0x16e016d960b680b64b,0x5ad5fa51a9b4a661ec,0xa5dcb9d5a3766d2995,0x355d9a16f0da56b85b,0xb69417016877616f8a,0xbccc7c2e1137a36eee,0x23b8b66550b4cfb5e6,0x541719af7617112f77,0x76173017285f85c82f,0xb4453eac17412e1739,0x7486bd4b77b1708dd0,0x2f285d605d45da7761,0xbc0bb80bb40bb0d707,0xbc007af6baf7d6bb0b,0xb85c2f121936d5ebb0,0xa2f2c2de19f8c7d2e6,0xef2ed1784a82f20db4,0xbb5d9dc5977617208c,0xf405eeec285e605a84,2]) (by decide+kernel)
def stopd8_6:=stops 40 [0x3fc03e447f807ca8ff,0xf8ff00f931ffc003e,0x3e0993fc03ec87fa00,0xf9c01f1fe01f0a3dc0,0x14bf002065f007ca0f,0x8043d2fc004297a002,0xe009f0158bfb0b005f,0xa9ac5785385495e39,0x15300fefc002a4fe,0x74002a4fe00152b0fe,0xc2a440cbe0015238ff,0x852f42a4214bf1031f,0x87f43d1fc2147f0a90,0x1525aa4f8e785493f5,0x25f854c02f8305497c,0x605497e15210bf0415,0x53fe007f0548e2fc]
set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 232 757 [0x5ca5c8ec45962e56bb,0xed776bb0765dda17ec,0xb2172bbb5235f62e52,0xd7da0eeec5eda2e56b,0x606aedc142e68b6172,0xafd14ee66d0da7d41f,0x6223f9c89e8b034863,0xf522130e87c25225e2,0xa068aa2d72b5d8a42e,0xa8d6408b776bbed90b,0x6b65ba3b835baae296,0x56b53b73d9c46da3f3,0xa55a593ecb5d2f6c11,0xbeecb6e91dcd56eea6,0xf7b69ad07fb23b9b4c,0x5ba0e54cb0f54bacc3,0xeafdc3d5ba8ca5743d,0x43dc3772199a920ca1,0x50d7dedd8403687f59,0x6dab8fae1fd7f60c8d,0x1d1a6d98783266a2a3,0x7f4ea3af1307d7c435,0x15a5bebd615a300498,0x64c7eef59b856bafee,0x94cd15]) (by decide+kernel)
def stopd8_7:=stops 40 [0xa70100fe0a70c00fe,0xfef000be0a71000ee,0xff0a700e0fe7414e0,0xff0a70010ff0a7040,0xef0a70038ff0a7180,0xbf0a7a400ff0a7340,0xe0a91fc013d97e6a60,0x802f47bc017e1fe00b,0xe3a600bfb0d005f8f7,0x865791f802dc74c016,0x70cfefc0070cfeac3,0x870cff740070cfe010,0xacb0fe015897cfe003,0x5a25f84d80ac7f80,0x8fefc02b1fc48200bf,0x563f8056807f06015,0x3a0158fe1002b1dc20,0x80563fc056707f]
set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 338 793 [0xaa7aa4babb3655a78a,0xca8ceb6dae4ca34a78,0xad264ad37512b4c6e4,0xfecb6917fefbb4f946,0xbbbf629db562fb2ff6,0x958bfdbe72ac9a14ed,0xecdb6d94a76e9ce952,0xbbe3c6a84adaf7e7a0,0xb58beb251b3c535cb6,0xa3bcae70da58bcfeb0,0x836aecabf809e8a67e,0x85b087eec8c537ee52,0x66c4234c53d2a88af7,0xb8622f85d5114d6efb,0xd5d0b4e2d5d7d96eb0,0xa3ceaedbee1ea80642,0xddbd1fda6aac947ee6,0xc6d3179fd6fbb43def,0x565ae297b45b03fb66,0x83984d2fb4fdba29e9,0x926efd8b9ed56da756,0x3dfb5512b6da60e2e6,0x25430134968391dcdb,0xc7d2a180d3958321f,0xeb8955ffdd89ea117d,0x9f5fadfbbaf6bf4d89,0xd5340e96baccdbc52c,0xf6b6fdce35923962de,0xec4927ad72dcb4b366,0x22acab363d5a74a2af,0x6d74abf493cd227bd4,0x541b0dbecabf7bf763,0x23b935f89e8654d909,0x26bf95362549eb5ed3,0x95c0e8955a6defc4fb,0x7ac88d35adeafa]) (by decide+kernel)
def stopd8_8:=stops 40 [0x3fc600ac7f80ac10ff,0xca8ef3402b1de02b0e,0x1fc26eb17e23a3f80a,0x8afad00be0d58be2d1,0x7e0ab17f58224af115,0x5f58717e32b17f5821,0x561801fd59515e6ab1,0x560071fe4562001fc4,0x5f80b0f2fcdb4017e4,0x4c017e2b200beb1100,0xffb17005fd8a802fec,0xdd07e01d0be003929c,0x7f08b802f86d4017,0xf003fbf0008d3fa97e,0x30fc00fefc0321fc83,0x1f80463f897e007f]
set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 293 449 [0x5c1a10d65e51aabffb,0x5a59dcf7a0cf45bed9,0xa401991768ad7d868e,0x697ec34e25d9ecbf61,0x5c8c2d839f37eebfbb,0x40671d30d3c477bf6f,0xe6c352197a4f0d440d,0x6ebf168f376b060a13,0xc34f0db777eebf9777,0x367bd196ebf0d40262,0xf7d7f75f9a6feebf97,0x686a406a24b8ec1a99,0xa6f7360f9fd60ebf37,0xdda9bd579e1aa0cab6,0x4e7a3d7bb676aa9f56,0x9c3543d6571ebb708f,0xd35bdd170d546929ec,0x47c599b2a8f507665e,0x7bddbc87d6d355c7a8,0xb5d2f5b78d07ab8f5e,0x3f035619bbd50fa56d,0xa03590358035725342,0x1c3035c035b033e035,0xf00aec0ac4090038a8,0xc280b680b640b300a,0xcfc0cd00c500c4c,0xb001af81af01ae8e0d,0xc1b201b181b101b081,0xa00d9c0d9838a83651,0xdb00dac0da80da40d,0x370036f190db80db4,0x750374037303720371,0x120811f9e3a6837603,0x90de00ddc7530c5486,0x2024201c4033e03171,0x8e64341031602db02b,0xae81bd81bd01bc81bb,0xe006bc433b0ec1b781,0x5fab06f806e206be06,0x6c006fa2534f43771,0x3622186e606c206e4,0xde80dfcf786fc58374,0xd40d8c0e0471d0e000,0x430d]) (by decide+kernel)
def stopd8_9:=stops 40 [0xbf16b005efe0028fe,0xc0021f603d17e20a0,0x3fc3001c7f8c0c00ff,0xc00fe0c0151feb8300,0x204fe16b0c00fc16b0,0xc00fe0c00204fc0c00,0xa00be0c004e4fe1050,0xc03d1fc2361801fc14,0xfa3370c00fe01e8be0,0x3f8606007f060010,0x60038fe0c01a1fd203,0xfcb83003f8d06007f0,0x7f060088fe0c0151,0x1801fc180263fb806,0xf83008c7f120c00fe6,0x1fc19e1801fc1800a3,0x507f4e0c00fe0c03e,0x11a802f830]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 414 898 [0x9c2535604f47eabcb2,0xfb4565ae965b4adfb5,0x55254be9fb9ecf6574,0xd3ad0ae787782a5d91,0xd4ec1eade5bb53f48b,0x6c8ad3ae7abb1710a2,0x5d57515ab0aa597ad7,0x67b661cd3b6877b2b5,0x9b0e563b0e6a6c76c5,0x8a56474eb5514567b4,0x25a7b4ec3a23b96255,0x61cd2c668ad369cdeb,0x1da24db1aa7b361ec7,0x9945e563f4abdb138b,0x9eecea21b2c7e9ebdd,0x69abf6e7a66e93ac86,0x386bdcf2f673da2876,0xce8dc890b446518146,0x1a0908958968c3d3e7,0x96c40cc6de3494a532,0x9aedbab0a8a5fa1311,0x234ec3a566a712dbce,0x2ac7acbea1ec74a5f6,0xeb4d0dbb2fa6556bb8,0x513b1b1e91c6edc766,0xdb11a576b61f2fad72,0x1d5d5ae9d89503297b,0xc6ecbadbc4ea1cad7,0xe8a2b3a932fb1326aa,0x37455d6bc919b8be0e,0x3c9ef7eeb9d32aa61d,0xd89564b9eab9ee6c1f,0x9ee6c983bbead6a2e7,0xed7ab12eb52ecf3deb,0xd56ef6bd1b0e7a2f65,0xa089d25d14d975af79,0x62bda96cbd30e46978,0x6ddbd48e374eaf752f,0xe27352f74ae74d87b1,0xea6cbd55fb45e28e2c,0xd556f3c99287235244,0x3d3c5ecdd7fa972979,0xb7b9b526caafd59a57,0x1d287354c79e566317,0x5a35173cd8756c574d,0xeadae532cab8b48b07,0x2f6b94691b45bd4344,0x9648fa]) (by decide+kernel)
def stopd8_10:=stops 40 [0xfe180201fc1ea00be,0xe3f8040687f48010,0x2e0100fe340201fc02,0x1fc020223f8040547f,0x8c7f120100fe60020,0xdb24017a0200a3f804,0xbd002765f802bf2f,0x8e2802fc95c017e2fa,0x17e00344bf0ef005e,0xe304003fcc0027c3f4,0x477921000ef100071f,0x3f03bc4003f84001,0x853f04000853f83bc4,0xd12f84000d13f84000,0x3c67f07e88007f000,0x60400378c08007f080,0xfe100341bc60013c,0x210]
set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 320 796 [0xc868a085e44bf0d0c2,0xe2dc3d603d519ac69c,0x435cb61ec9287b007a,0xadeec4f40e6e61b0f5,0xdb21ed86ddab0f683b,0x5dddd89ea9eabb976a,0x4774f9d9b87ac43a7d,0xeae1e1ee9287b844f,0x643df27ea35687bc33,0x4f93c35203e103e00d,0x13d4335587c607c45d,0x1d0f90643d73de1e99,0xd0f680f9c0f980f94b,0x86c87d407d227c3e80,0x70f50fa9f343eb227a,0x659ed60f707710f605,0x7b7d96e645b5be97ee,0xe64ed615675d955561,0x5a9d6356dacbda6aad,0xa9ab2d74b0fb40fb0b,0x7de1dc3ee1afcaddd4,0xf68287e207e02d56e8,0x7e42dd6ec0e1f702e1,0xf427da0fccbb0fbcb0,0x43f507f0fc8643f003,0x55a3e1f981f88f63f6,0xade8fdbc1fb81fb054,0xfa2c1fc966b0fe029e,0xd66ce33683fc03fb03,0x1ff01fe9b6ea2b7cad,0x8b0802080056341ff8,0x620291f1010100c100,0x1c9a684062ccfdb3f,0x6ac68409040819a761,0xfc01fb020505354f75,0xc080407f446941fc81,0xee88181dc40b3cc880,0x40103c103810345b4,0xd398dd899951a55991,0x824082254141a312e,0x2e082c082a08280826,0x83608340832083008,0xcc883e083c083a0838,0xfec0fdc296a90aa82a,0x11744210ee2100d7e0,0x4ca4aac6a9fc211821,0x68eed620892bac2121,0x2130212958d5d9a]) (by decide+kernel)
def stopd8_11:=stops 40 [0x3f8608007f080010fe,0x38fe1001a1fd20400,0x200223f8d08007f080,0x7f080098fee02001fc,0x3f840008d3fa90800,0x1fc20004c9fc8040,0x400147f121000ee602,0xc19e2001fc2000a3b8,0x5f0800a0fe1003e1f,0xe44600bf6cb005e880,0x3fc6000893fca5c017,0x2f800a0893bc00e089,0xb0fe0fb005f0ad80,0xc3002c3f802c087f02,0xc7f0058d0fe900161f,0xb111fc6802c3f802c1,0x5811a7f5200b0fe00,0x1000587f0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 426 503 [0x77135abe9dd50ebd1f,0x38428042718ca1048e,0xc7451682c00279099b,0xe3c75842919f0d1c0,0x1335c40b25100c0ff4,0x910a85bfdf9ac42004,0x42b152a51696e3eb5,0x885c47c414042d042c,0x2a05c86d516842f2cc,0x45bfda8b5e10c08f88,0x90063c04f4147d910c,0x1030bb0ff80e40bb86,0x190a352d10841058d7,0xfbba20b8f5df621982,0x1060fb7a21a821a11f,0x67ccb3d4aed84f613d,0xf4ab213e04f7d610d8,0x73ec41929cbf998fb3,0x10e810e410e08ff843,0x2a642999af7d88346d,0x443b23e20d8f43ff1a,0x52295676b3f51f57cb,0xd0251095ca10f01070,0x912efd10f4fb526827,0x44ae840f043e040003,0xa109c1b10941088107,0xf0bbf7ec430042b149,0xa6d11008fd8510fc10,0x288827d8864083c05c,0x202218c8fe16102210,0x3f0129043fed7bf622,0xdaf7e85cc295416081,0x40101c101410040e48,0xc4260423041f136a10,0xd10cc10b852a842806,0x4804471511181114b7,0x3d1128fbbb889247c4,0xb7daaceda974a84fe1,0xa974c1532751f6593a,0x2fda5ab5843c19fb3b,0x58552e9d2c44b1e8b6,0x3c044c05c44b23eac5,0xa8191566444c051fc4,0x8a75061805ce058604,0x9a2a546454a19d019c,0x8a0089e04a6089c08,0x8a419142288cd94ea7,0x9422a822a0a7508a60,0x31a0ba00954094cf30,0x60115c1158612ace65,0xe47116894459131a11,0x53c35cff70a00664f,0x20a96bfe71b46b7ba9,0x19ca22b1e54a81f75,0xe2d88b64a375ffdc20,0x45c06eee1408a5d08a,0x958a3bca36b6b74828,0xf768e56445d25bb54a,0x8152abbba90508bc57,0xe36cf8504040247c45,0xf74a22f89057d3bd7,0x8230176bf27a3fbbb,0x558ecb88a27daa5423,0x232023195fca231090,0x4b4ce508a6431148fa,0xbfb0be232822c8c9d3,0x96]) (by decide+kernel)
def stopd8_12:=stops 40 [0x2f802c147f3000b0fe,0x43f9d02007f00119,0x3a9000fe743001fce8,0x1fce800e3f9d00687f,0x547f3a5c00fe74680,0x754801fce80223f9d0,0xf3a4000fe7400234fe,0xe002e8e002f9d00c87,0xfe744801fce98003f8,0x802f9d00147f3a0118,0x2383f8100707f075,0x7f4800e0fe1801c1fc,0x1c1fc007383f803470,0x2a707f2e00e0fe340,0xfea401c1fc011383f8,0x7f2000e0fe0011ae0,0x1c1fcc00383f80647,36]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 369 1108 [0xb2d7f614466376a972,0x536445f16ca331572f,0xd423408654a2338ffd,0x552d74c8d33f4ff551,0xa0685521749ad28f4b,0x11ac11a811a4f66bba,0x623684f775e9a311b0,0x6f3d2a074f1ca11b80,0x2380b7775c1a3cba84,0x576239823902388e06,0xd567688e87a552f75,0x755775e988ec08ea32,0x23c823c023b977e957,0x8f808f643d54623d0,0xfa5ddb1ba7e954bdd5,0x900036447f3688fc08,0x242024182410c89020,0x218eeabd2a27aa2428,0x251220f4aa9890e531,0xe7ab2fa554c48a0489,0xb573e6c48c3fca122c,0xfaf73c48e29891a33c,0xc3934a5a69fdaa369f,0x6447d04770188de08d,0x301228121c123c122c,0x9cf1240a3699123812,0x4b4530b4c8533d4248,0x8249084d23d499d28d,0x4b824b024a824a0249,0x23c023b023a023882,0x4c02430241823f023e,0x824e024d824d024c82,0x508250024f824f024e,0x12e2349ae251825102,0x72046a04a42ccaa250,0x27bc4a63d2a1294944,0x1912a0129ce12b6894,0x2510b65f5c46b04a9,0xc167a67eabe954a255,0xace3a84a315c479046,0x26548652634b355312,0xc048b1c23d02398845,0x89c4ab04a73d9a644a,0xd1acba81bdbbaf8e57,0xae0ec8d6c1fd7b07fb,0x7bb12b49b06b6abdbb,0xbb7b77daf760fed990,0xecf61e257137e8d1d,0x7e07baf59b6dfa3536,0xda2579f41edd99daf,0xcf775e93fd1a65512c,0x5ef0393c4b204b126f,0x75ee789680389667a3,0xdd999b07f46bfcab7e,0x56bcddaefb41fd1af6,0xc03895a7d12d4b33c2,0x94ced3a25b9e8d096,7]) (by decide+kernel)
def stopd8_13:=stops 40 [0x3f800a707f008ce0fe,0x1fe0804a3f85fc100,0x1f12fc35c017e1ae08,0xf865802fc100b47f80,0xf820010e7f87282007,0x7fb00400ff0010e5,0x40051fe080463fc902,0x8201f0ff0cf0400ff0,0x17e080283fe702007f,0x11005f916802fd09c0,0xfc900087fb00010ff1,0x10ff001051fe002463,0x87f8009f0ff0cf00,0x7e01a17e002283fe70,0xc007e800bd2fc00459,0x403001fe300223f4d0,0x3fc90c007b8c0190ff,0x138600]
set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 300 1208 [0x4200e5f856bcdedd99,0x68d6bdf05505c8a3a0,0xffaa34a47e4701d487,0xbdc8a562e5e8719d43,0x2d497665d2d5edbbb6,0xacfbd0cd19d00fc230,0x97cae32a02789b0767,0xe5b36571955d97c4b7,0x17a30a178718d4b7aa,0x6aefa535c5292d58e5,0x158f56be32a2f1438c,0xce9642f8f517858b93,0xe17cf17862ceabf59f,0xc693dbb2f1158fd325,0x346bb1fa16d6b7db97,0x9b6d37cd7329253ddf,0x6052ff9bb32f55e6b9,0x3a2afe8d17f7a474cf,0xd0bcbfb9ddcfe27292,0x8dfafe95cbc6a4555f,0x48a88583ff289ca48a,0xc097121a160e5d9fde,0x4de7f73f490d113160,0x22e9050b060459cfe3,0xa02d4359b1bd2edb3,0xcdb5451eaa737145ec,0x52bbde658babbd1796,0xdf5b4e2fb07e65964e,0x85ca5bbeca54e2bc2c,0xac4a17f7814c785294,0xf7803a0bea902988fa,0x28a80a60dba3ce924a,0x2f5240fd72d2411b71,0x6938997b296bc4b45,83]) (by decide+kernel)
def stopd8_14:=stops 40 [0xc7f002265f8c00a0ff,0xe430007b94a802fc44,0x43f92a4017f2000a3d,0x2fc6040343f8eec03,0x42e00bf004c25f8988,0x5f806918f72401a1ee,0x866802fdb347f6cd00,0xc7f9a0038fd0f3005f,0x4c9fe007643fd0001,0xe0038ff003851ee007,0x892cd003f800e507fc,0x5f800c52fcd001033f,0xb678fe01b3cbf26300,0x25f880802fd752007f,0xe17200bf3400bf0087,0x20c016fa8016fa8017,0x14802a3fc]
set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 293 1236 [0x856f1450a2e577dbd7,0x4893dd6134ebb77e72,0x39204885452554eda0,0x9d77b407b132450122,0xa4bab78807b0aba4b6,0xfcbed01ec40cb9d92a,0xdc5656d10a07ed5c97,0xb68573dbdb5997b6d2,0xff694bcdb3296d3363,0xb97fb36db9fbd352fd,0x97173095b5f53ef70b,0xba98a2f26d00fc79ce,0x6f2dbd3807e2e8bff8,0xde6edd2caca73d6e2b,0x2ebb53abedc536db52,0xae29688b96b90ba6ed,0x21149b57d94ead9ada,0x242d131458d165478d,0x59f273d488502da3ae,0x42ee101f82715d96ba,0xf951da587b86efafb6,0xdef4f6ae1aa76e77b0,0xeb96f6d5f72fdfb6ee,0x4c596e809e3de15eb9,0x9e3ec5c01d1df6cd9d,0x728afcd7d75857ea80,0xb70573fa6daed0f7bf,0x5707f69d5336369fd8,0x96af2d5f6ddbf142cb,0x5eefdfb2165aa36dfa,0xdfc7747ed0ea4ea86d,0xbe6dbf52d7fed5aae0,0xb452ffbbb7f62f2d50,0x77d1db1fbda86d2734,0xa2fefb17071]) (by decide+kernel)
def stopd8_15:=stops 40 [0x9005f8fe8fe3fa00bf,0xb7a000b7a000bf12,0xf09f005ff0a400ffd8,0x2fcf1c017e01b44b,0xff1b1005f9e4802fec,0xadcbfb19005fd20098,0xf3a9003fc00a297e00,0xec6c7f4451fd114017,0x70011a7e8838008d3f,0xb400469fe20e00bd10,0xad005f8568008d3f42,0x2fc019c97e15a00bd0,0xcb8c7f2e3005f9e580,0x44fe4014a00feb1d1f,0x4cff0f14000ff40009,0xfc017e0024cbf40002,0x490003bc4]
set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 323 461 [0xe076e3bc1db012d04e,0x9aeccd30a54bb6f09d,0xec167417b8b5505703,0x84827098e399b3b685,0x16ba0ae00a58096c0,0xf101dc0efbb44f104f,0x230021a0279827901,0x13085dc26382588242,0xf552a4a68297025c02,0x61043503e303b91c2e,0xd1f8eeaf44b2048504,0x595c77757b853013f3,0x4d6f745db2a270ee8f,0x50e7facaa3d41d997b,0xab9e1de1607ab8f508,0x52cd9adb7763668d6c,0x9173a2fe3baf95b207,0xa117b2dd6144f411d9,0xc75689ea78510dca11,0x8c4435baaf4ea7b59f,0x7f33b56ed9533b36f0,0x7073bed976dacf6fa7,0x235450d7bd2ca1a676,0xc0a8d53da50d7951a7,0x99dc25982440231821,0x734d695c50d7bc50d3,0x91aa10e49f1b328f96,0x8efb4a1a6ca81adeeb,0x6548d5199969ad4f8f,0x13dc13d84677da50d3,0x4890464043a11aa1b,0x584f83c0e7728684b4,0x9ad15e874d689f24b7,0x176ca9c2328cd837c2,0xf8cadb5eb32eb792fa,0x9f609f43d55696e1f,0x9284592cb6d79689f8,0xd04fb16ca27e82fbd5,0x2b32e513f077a5f84f,0x15cfa34c685db2a36d,0x2f92745e89be08762d,0x9d1da27f827f1659a8,0x39126c66c5d2c4c919,0x4ca0]) (by decide+kernel)
def stopd8_16:=stops 40 [0xc7f3db005fa00028ef,0x17e28e00beb1f1fcf6,0xac877909802fc6140,0xbf003ea5f93a802fc0,0xf9b98fe00517e00724,0xa8802f82dc7f0016e5,0x1a65ede005ede005f8,0xf240141de28200bf00,0xd6423fa108fe84200b,0x5f8f6802fc524017,0xce00bf0e70028ff2cb,0x3f806d3147f8738fe1,0x51fe1c60051feda6,0x1de3c200bfdc00bfdc,0x71a3f8014a0ef9c005,0x8a97e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 375 387 [0x724005ea35417d052f,0xb7f6b7eeccd3f09c00,0x53941a462adf60ecab,0xb13845a265883d328c,0x5d9947f728a005ddbf,0xa28096142fb018516b,0x18140074b13880614d,0x8704e30186050bf006,0xc3bd0187025d01d001,0xac2858e5336cc8bf85,0x85022c21e02eaff65b,0x64352cd4687ca5d21a,0x9f7dd8503369d5a0ff,0x6c1d2166a411062455,0x37e2efdfb2e6825e0,0xf439283e603be0189,0x1370133012d412901,0x283014c82829f76141,0x1df882377e97342838,0x34261825d81fa01f38,0x5365beee89ba099a17,0xfbf66850df95142070,0x406fe5994629bf72dd,0x8acd40fedcb357d831,0x42183ecde0c512fdcc,0x8a1203fdfb9910a703,0xcee1f401e083628512,0xd31d3220c4b604a53e,0xef4c429d025f021901,0xdc12980fa40f08bbf7,0x86327421a02992de12,0x826780c580c5859507,0x8b831a2dfbb33360c6,0xa170a78b7df5f58bfd,0xb7f62eb7ca8a163941,0x66de5b6666fee517bb,0x831c08820bd859b96e,0x9b3dfa284c003aa1f8,0x80e08faab36171bf39,0x43f07f0fac0f14063,0x6144b804aa04660442,0x3f50fc42c71e8a1833,0x1a0a1639f44c404bd0,0xfd7a29850e2c3f8b8a,0xa70aae22192c507369,0x34d6945c444050d0dd,0x6b757fb1100b328c5,0xe1d0a7c16de376966a,0x1e17940c78285fc031,0xc805e50b8a2009ca0a,0x44b09cc03206a17f80,0xbf2aadd69135569114,0x4c203ae032403225db,0x41888a078c03223d88,5]) (by decide+kernel)
def stopd8_17:=stops 40 [0xd005e84e802fc4547f,0xfc69c017e0055cbd09,0x8c7f423005f8ef802,0x4017e4ca00bfb231fd,0x97e3463f8c7802fc86,0xbf9800be0d91fc006c,0xe78017678017e19200,0xfe3f8ff802fc012797,0xbf135005fd928fe3,0xf86023f4854017e2f6,0x22cbf4511fc45c117f,0xb88b8c2fc6d4617ff8,0xeca47fb271fc97e187,0xabf16e173f8bf6d51f,0xdaaa2fc20ff16f]
set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 309 1298 [0xe0aaef9d57699ca895,0x57f5a9f1ab133a94da,0x666d70356579d4d565,0x19deef81400e8b7bb7,0x54e546def52f81a54,0xddf068cda536895bbe,0xaab3abdeb3da72ab6a,0x6f1994a652b77bda9c,0xe06b9ea5d2b38d4eb5,0xb2abc052b77e02b81a,0xaabbb3f8d96caddcea,0x8ccae02b80a64a5b94,0xfcad8bdf6be26aa295,0x33eadfeb80a57ec5c6,0x542f5b65eaad680fa,0xa4903e89d692aa995c,0x1bb1546b85a57ecb68,0xb3bd5955316b19d1b1,0xb66c4bff00f832afd8,0x35597c3f65fb3f6d23,0x1c5c01d3eed0f57ec5,0x1676abfaa79ab799c4,0x96e01f053eacdfd5fb,0xee12956b3a2e00e9cf,0xe1a9bfabf70f56d153,0x5f6de3b68453e01f02,0x5c552b2dd6148a479e,0x552bc4d388f1542c45,0xad7135e01f0bbd835a,0x6caddcd565b2a03e0a,0x2b7115cf552acaf8d9,0x26895d2e9455e26b5,0xc986b6e2756ef5d56e,0x8e98830c0ab09cb7b5,0x2eb14ce3a01309a1b8,0xee3bc8055c820559ef,0x497fabed200f87f92f,0x1c011090]) (by decide+kernel)
def stopd8_18:=stops 40 [0xbd5947f5631fd5847f,0x2b4bf1171457921172,0x47ffc1265fd958fff8,0xa47ffd78bf5671fecb,0xcbc7ffdb8bf56b1fd5,0x6097ec0304bf53b1fe,0xf0c1145f860c62fc90,0x25f860fc2fc33c304b,0x976a17e182a0bf9c18,0xbf387a85f899d42fc,0xc2902fdb5ea17e21f5,0x17e5f640bf208aa5f9,0x4051fe4aa103fca3c8,0xea840ff0cfa840ffa8,0x42fea322faa10507fc,0x2a1]
set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 188 887 [0x2bb852b092f4cec6e2,0x812b3dc34297929d27,0x119bc37f250df44629,0xa2989287021db18380,0xd14c817de745cbe370,0x557fba8b2f54d0a661,0x501f614d0aceb56674,0xaa8a745ad57c536053,0x85372e4a07e3159c33,0xf0a172e755f14e007d,0xdde2caef14e43a1f96,0xaedea14ec778a29d10,0xa42853d05b4a29e08d,0x19be90a946e18a7c23,0x1fabbafd1728a7e3bd,0xd77d853a0bf150057f,0x5791adb869d2b3fa1e,0x4f453d211a77ab4709,0x57e97cae514f0f7c21,0x3f5696b3a83a95e0fa,0x63f56949c5dc9506d6,0x47c7eaf0a83295fa5f,0x18a824335e949e586e,0xbfb23b7a85422]) (by decide+kernel)
def stopd8_19:=stops 40 [0x2ecbfa988bfa818bb,0xc2fea04497f50417f5,0xa2fea1a2fea342fea0,0x5fd45c12fea262fea2,0x2e197f51154bf385a8,0xa17e5f63fd42fb2fea,0xa851e5fd45c72fd716,0x6665fd98d42fca3c7f,0x18bf2550bf6150bfa9,0x17e19f50bfa828bfa9,0x17f51417f3aa17f53e,0x463dc912e903dd6ec8,0x166e5fd9a902fc9748,0xf88789997e4bb88b72,0xc81ff67240bf20b7a5,0x804c]
set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 243 1347 [0x49cbf871b951ddf0f6,0xa99ff67f14ae3b0ecb,0x2d3f5ac4e42eefa575,0x134236b027486404d1,0x95d77ca8c8f45df290,0xc9c572328690310951,0xd7eabe8c09d2190b57,0x5813a43231f4a2f1dd,0x26874a74500ab1485b,0xc91cbf246b4a446c50,0x23288450170027486a,0xa3917eaf1bbe7a2164,0xc7d280b8013a085ae1,0x5180202e0ac85470c9,0x9c7d2ab0d5f247d7f4,0xc9c05c35dbca04e90c,0xc9c52e87dff451d170,0xd1d155cae86ef23a4a,0xeae29459397d54aff5,0x4b84e4cfeda862b34,0x6755f24e31604e82ca,0x116defc2804205cae8,0x6d2e1f97fa1ff7d34d,0xcf6f0a5366f96c8c59,0x57a6b454b167026886,0x297237ca40338f45]) (by decide+kernel)
def stopd8_20:=stops 40 [0x6640264ff1332190ff,0x84cc81fe484cc81ee2,0x3bd9d8fe2664141ff3,0xfc817e70f4881fe742,0xbf206d25f90b3d2fd6,0x7882bc43d917cb9640,0xc43c117e21e1125788,0x4c817e6d23f8878c2f,0xfeb41205f90b3f2fd1,0x7f322011a7f526440,0xc881fcc88643f90322,0x99108c7f126440fe60,0x2f4204817ec880a3f,0xff440bf105205f8409,0x2fc310547f8c0c40f,0x57e40bf1f3205e8f99,0x57902fc4ec817e]
set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 173 1340 [0xba820c10bfbfc0831e,0x590158c570418027cf,0x6605651eda55b025c1,0x60ace6dcbca08310c5,0x3ffde16ce70ac8011,0xec2cbb72e3fe98a29f,0x14fcf22a981300bf55,0xd76347ddb4de2b01ef,0x53759be5466f966ed,0x780f87b1d3f228098,0x3f07d3c7aedc54015f,0xec59957d6f765c01d1,0x6d4bdae80f853dba81,0x981eb9743fdcca86e,0xb40e457bdc9a9772a8,0x3da3cae352bb8f52e2,0xb2d9413405692d687b,0x9a2cb6573d01e815a8,0x40c4056b3d6f5a5340,0x687f59d7fb7d5b9653,0x75de5bb4b65b2bbe8b,0xda0489e47]) (by decide+kernel)
def stopd8_21:=stops 40 [0x2fc95c817e15e40bd,0x10a40bd085205f8e29,0x4f87e902fc344817e,0x484103bc608207f982,0x17a3de40bf104051de,0x97205f911902fc7bc8,0x28224ef1840224ff2,0x2fc80f897e1ae40bf2,0x440ff087205f86590,0x33c1103fc110147f92,0xbf044141ff381103fc,0x6103f42f4817e11640,0x8c2190ff403081fe68,0xfc90c207b8c201327f,0xd0bf184141ff386103,0x902612fc4c4817e8a2,0x1220d0f7217205f]
set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 185 1347 [0xcffd8efb40913cb656,0x96b6df5b6fa3f696d4,0x28ada5d15b08fec035,0xdc35f95bba900f859d,0x15bc5aadd03043b8a,0xb15b89715b402cc15c,0xc57223ffb027c15c45,0xfd915cc94571056f26,0x87ca07482b807508a1,0x4bf7d3d16d365faff6,0x7ab04f83a3f8b28200,0xa47c8c09a252b1f6dd,0xd2f95caed7bda7568c,0xe95c2d587fd2b83eaf,0x97809a2ef95f95bdbb,0x9be57bcab813453161,0xc4b8aea38df28ae84d,0x750400217f782000ae,0xaee0aec7d5aae2b89f,0xe870af232f45782570,0x9715ecbbed82004315,0x2d196991e8dbce15dc,0xf47dee97da2be0ef]) (by decide+kernel)
def stopd8_22:=stops 40 [0xbf6d5345f906918f7,0x5c902fc98c817e18a4,0x3205bea205bea205f8,0x5fd8205fd220a8ff08,0x4131fe36240bf3c920,0xfc815b97f68640bfa4,0x902fe752207f901452,0x41c80469fadb23fb6c,0xad205f8569008d3f4,0x2fc819c97e15a40bd,0xfdb6c7f6db205f9e59,0x5f900932fd0100933,0x101477924040ef13f2,0x817e83a3fa0e902fd0,0x80ac877909902fc614,0x4bf203ea5fda2902fc,0x4072]
set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 191 1352 [0x826dd697681564baff,0x3ffc6fdbdffdf4c809,0xda2abedcb8ff3698a4,0xf97dafffb7452fb57,0xaeed9bf6c315acba6f,0xbbabdc95f07f8574bf,0xb7bb2e00e8af83e9e3,0xef430330dba81ec2be,0x8595181564a8c3f2ea,0x5f4f0be6d79b4f6575,0xeeb791dd02688729d1,0x26887e674677959dac,0x5791ddf32a1cae87e0,0xc791ed8604d005a9e6,0xa5874d68afe4aeb0af,0x6208e18ff947fbad2f,0x96dbfc5623cba1fe0,0xcf2a9c2ba9e5d6d160,0x4ef3a2bb1e556ff158,0x1f915e7a0a11e4d793,0x65b78f48e547e451bd,0xe3578d52ff95e3d6d1,0xf1be1ed872ff35]) (by decide+kernel)
def stopd8_23:=stops 40 [0xe205f9488fe52240bf,0xa0ef141205fde205ed,0xfd07c7f41f205f9220,0x28ff2cb205f8f6902,0xf9c58fe71640bf38b2,0x902ff7102ff710147,0xe405283be71014778f,0x3640be4571fd15c817,0x5f84e902f4274817e4,0x74817e3be40bf1a720,0x817e4ca40bf6dd1fdb,0x1d5205f8c7902fc864,0x64902fe6102f87547f,0x49e5f9e205d9e205f8,0x5fb6f8fedbe40bf20,0x1352]
set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 289 392 [0xad0006547e37fbca5,0xc082aa9ef466f15c8b,0x28f7cb77e9bdc2c102,0xa667bfec18a2547e06,0x3a8cde2c18b7e8aa80,0x62ca62ab82aa96f6d,0x63094577018b351590,0xe1fa6e5eb063037a30,0xd8520a91f95e520a95,0xae2b98b657ac8b082b,0xa47e579488a579453a,0x280c780c794c5b7888,0x90019003e2c30f222c,0xf77c36ad8c0a974441,0x87055a0c0a955556d6,0x582caadab756c58805,0x62b6302a566eac8f85,0xd981436b7baef0d832,0x24a29a860503262aaa,0xde556ee8b140b120ab,0x803282bf4c536055a2,0xd0d567f43955872832,0x9725065806586458b1,0xaaa6f97f0dab63c681,0xa1e344254a2c600cb8,0x163cda28b1c0b1a0ab,0xb2a6f212b68afa2a6f,0x5780bff32a9bc51570,0xa1bcbfdbe64dff23b4,0x37cbf86d5b1e3528b0,0xbe0a700aba5bc78d23,0x5d2bf2b92fa54de28a,0xb207819a156b3b2eb,0x97d2a6f1598da28b22,0xf68af40b2418740cd0,0x28b0c2be2c99b7ca9b,0xda20cd80cd8acaeb0b,0xf1fb52aaaddfc7ed4a,0x2b77]) (by decide+kernel)
def stopd8_24:=stops 40 [0x82f8854817e2f640bf,0x8c7f6e11fde142fde0,0x3c2fde042ec13c2edb,0x2a2fd73c2fde0e2fc6,0x85dbc08d2ee93c2ede,0x85dbc105d3cc85da07,0x6f2d1cbb781025dbc2,0x965dbcb492ed74de17,0xed35e176f1b84bb796,0xf0bb78dc65dbcb4f2e,0x38bb78d0bb90f0bb18,0xa8bb5cf0bb34f0bb78,0xf0bb60f0bb7888bb78,0x30b77828bb7918bb24,0xdca]
set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 206 413 [0xc00ed96da8ace12bfe,0x55e6459505942ce15e,0x63e664baa98b2c739b,0x1660165c479b651ca3,0x2cc889d79ed3ca1650,0x23c3f3c3cb27ba2cd0,0x28b361a2ca80fba89d,0xa09b0438b3822740cc,0x71678873a89d18e8b3,0x112ea1680167c13bc8,0x8764ea2746345a205a,0xa33362d210fced168c,0x402ca82d382d30c8b4,0xac3c2d582d502d482d,0x816b444ea1c59811c5,0x6c816c416c016bc16b,0x1ded1c1c38b4e13dd1,0x43c38b680b661d44ea,0xb6e0b6c2794c8b6a,0x2dc90e89d32abd8b7,0x16f0653ca7a2dd82dd,0xdcd8b7a438b4a32aed,0x9a2df82d402df089d2,0xf770eb70e2e012e1f6,0x1c5a92ef6a2742e090,0x170c7b0e2e10b45b32,0xc17181714645c421d9,0x5ca05c921cd1720171,0xc019172c16a844ea1c,0x89d0b9a33b61c5cc05,0x8cb62e102d582e710e,0x181f948a]) (by decide+kernel)
def stopd8_25:=stops 40 [0x24a5fda88fe24a18be,0xfc609297e24a10bf04,0xaa8af3424a578928e2,0xf0928a2bc909295e24,0x2f83320c13f8314647,0x332087d7a645f052b2,0xfe0cc871fc303323f8,0x882f8332547f2e0cc8,0x1810c8de0d1645f5a9,0x43f8108647f18644f,0x86438fe182191fc219,0xfc2190a3b890864770,0x6568ff6528be04ca51,0x602647e87282647f82,0xbe18c821fa0990e3f4,0x6323dd904597ec82c4,0x605917c48]
set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 206 1487 [0x8f9b2e3e4f7fd94dff,0xf3102441024418420f,0x12648826f2612ebbb1,0x7d332e7733036031a6,0x7a26d57580c32c8f2,0x26023407cbf9e1ceb8,0xa87208329b234c4b5c,0x26ff944550eb4c762e,0x832de3601acd08be69,0x5cf880d626ea52a80f,0x780d647c9e3ea16775,0x2f0c2ee20598819d10,0xc7ec8c2ee2dbd47c81,0x500905d45a9a10985d,0x94a05d13a203a88eae,0xc32c4f2ade1818623,0xd030c96d70c0ba2744,0xab02949d101f83113a,0x74d2ca4aca6c409e25,0x513a602d435c75599c,0xf13b9118d96c0ab252,0xab41cefb4d01ec5919,0xf6118ce89d2513339,0x3d9f48cc7955130b8,0x3aeb1387de]) (by decide+kernel)
def stopd8_26:=stops 40 [0xcbe643851ee19ac8bf,0x8405917fe1917cc840,0xc8b70b9645f87fb22f,0x16f41916e106c8b7d4,0x7f0ad645fdaa8ffb19,0x7d6b23fb20932fed5c,0x2a2c8be5d51fc51d91,0x49645f5ad8ff79917e,0x3862df7322fed747f1,0xbd16b285f86c05b86,0x41392fc414a17e2d65,0x50bf29e8bf11b285f9,0x5161fc2de18a1fc66e,0xc606287f862810fb0c,0x8ff5c18a1fe18a0e3f,0x628a]
set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 231 1240 [0x885ec15dc7459d0bc6,0x179457fa2e91c8b841,0xb8b860b3c01105ad0f,0x68b3e09de79ce17685,0x70b8a0b40585da19bb,0xdb368b425ff34d176c,0xe8ba60b8e1bec5dc05,0xfc5c805a200d03ed5e,0xf4eda2e48671a2ee8b,0x4b6736d333cd8b947c,0x96dfc5ed368b46016a,0x694b185a4118bdc5ff,0xae172cb0bd61d35951,0xde4bba2ea02e61f663,0xc1a29851734b00f60b,0x8be2585f03e8baa0b9,0x2814a5f342f916b7ce,0xbe800f00bac6a2f98,0xb17dc17d85a2fa9dd5,0x877b17c817e0b014a0,0x7ec7b17e8b7ec2fc96,0x258717f4b43cb17f01,0xc30013fd9ec5ff05fe,0xc3cb1808477b180416,0x2cf72c380f40c06596,0xec4f4c1fad860405f3,0x866d66b37b1814b7f9,0x77bda3f85f439cd181,0xecc0bd05f53f8a17c4,0x80c040c000bf65f150,0xaa95dbd6679aea18c0,0xbec4d34ae7f17f0679,0xdc9a280c406073d6b0,0x5d17]) (by decide+kernel)
def stopd8_27:=stops 40 [0xb2fed7c7f16b0c10f9,0x86097a1021825fce16,0xc86097e20a1825f840,0xfd06097e2361825f89,0x2de18304fe3370c12f,0x3030609fe1960609fc,0x1820421f61830551fe,0x23fdb08fe1820421f2,0xdac0812f8404097cbb,0x4717e30204bf081085,0xf081545fae0812fc20,0x812fc205317fc0204b,0x414cfcb70c57e5dce0,0x4143043ec319f843ec,0xf8f2862fc41430e3dc,0x4716e20b88b70d6c65,0x17e20bf0b71e51fc41,0x176c3]
set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 226 1544 [0x46c4902bc025c71d87,0x409a1a1b118da1dec9,0x2a0d92f76231977b16,0x9f6273d80f4686cf6e,0x472664cc91ec0fa62f,0x72f8794d2f5bd694d2,0x7b2078497d1940f08f,0x362c7ccd7fe6d90204,0x784979439d2474bd93,0x623a48c42810694070,0x490e99674c045068a,0x84487875a603b83a1,0xa324dff03680250072,0x2843d849f1a370e86e,0xbac81b41d23489e581,0x9741481280b9702ce3,0xe898ef8ad63b0e6287,0x5902681aa2a6112f12,0xa2a04d06113b6b7dec,0xe46d89ed145146d2ca,0x6b7ecf76872098483c,0x8df5682685575b7e4d,0xbc804df65b4bdbfde4,0x8723586e0fc804db7f,29]) (by decide+kernel)
def stopd8_28:=stops 40 [0xd2dc95c317653a18bf,0x747f0c10f34fb1393c,0xaf0c71e5fdb2862fca,0xbb3d86dc315e40618,0xc5f86139087d86139,0xc30689761842cbf1ab,0x189f0c2ba5b8c8862d,0xa5f45788d85295e27a,0x2945dcbe0c14a10fb0,0xc29442cbf1ab0a52fc,0xa52dc294344bb10b1f,0xa515d2dc644771910,0xf0a531927c4f42949f,0xa52bc294717e30294b,0x1b1018ee0a51457920,0xe61e18bf11b0c10fb1,0x5657911862ec35b397,0xf49]
set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 236 1586 [0x7c81c09d87b1bea536,0xdcd63a011081204390,0xb7f9c8d97b4b7bb43e,0xd2b8b98dbe46cbcb7b,0x936f95574ae2e62555,0xd50c3815a73bd93b8f,0x38420d5d4f226140a,0xb7be8d29b01f82b0f6,0xa49b01a63d3a563a56,0x87b80fac41c76f3092,0x45a0542b582e187024,0xd938d37fc024dfc988,0xdffb252817b602f840,0xed8c13200da0b9f165,0x7faeff8381b4173f7f,0xd8cd6ebb279a86436f,0x6170d86c58cb560d04,0xd055c7d7697c8c442,0x2c34b7101965802416,0x56f032cb1e96f5eb03,0xcb0ce174ddbec40658,0x429cc80cb2c8abbd40,0xed8f53ff9904ed9140,0x6c8ab512f15889004,0xcf8da5bdc397381441,0x7bb438879cac6bdcf8,0x623370f60248]) (by decide+kernel)
def stopd8_29:=stops 40 [0x7e60218bf0c112acfb,0x821f62037a3b830a19,0xc50fd17e603e8bf0de,0xe8224af11e8af1431f,0x3bd15fe8717e33d17f,0x17e66e1821f7e9415f,0x8dce7d86b6b2feda43,0xbc3043eb106087d860,0xbf2550c5f08f862f85,0xbb3ec2bc317e2fa18,0x1c50c5f057862f8304,0xe0182ecfe0c102ecfa,0x7e1de18bf0c17698fe,0x3043ecc0627c30429,0x30429fc1de2031fc2,0x84060d13e8304297c2,0x302031bc604063f]
set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 256 1551 [0x197c2b4b7bb43fbfe,0x4032deedf1984e7198,0x3e19903a3319619883,0x21c08000a21ec6652c,0x998198c9eaac2b4662,0x33393bd63020419981,0x340746661c333003d0,0xa04092da5ced433483,0xdff319b019ac30cd40,0x8101fbf19b4365c6f7,0xe01c85866e01083ac0,0x213ad4d81c81a570cd,0xe4066d1c3388338007,0xb7273a7b3a575980,0x4209ca80b706730672,0x383e9f3c9d32707b30,0x3be3b0e4fc0fb53079,0xad01e7633a0667ce6,0x8308868cec1d8cea18,0xcea1993b19dc332308,0xec381561ac33b0c9d8,0xf40cf20c660cf02dd8,0xd19e819e48719ecf0c,0xc0dee7633e065bb739,0x3732dcdcec67e067d0,0x3f033e84c6800c33f8,0x8c741a9bdcefc33f83,0x8201931b8d0202361d,0x83420371a0c5411b06,0x6db0f6646810d26342,0x66e00a12c343031f1,0x1c1634310ef7e54687,0xf106882ffdbc0f1a,0xb0d180d160d1458689,0xe2ff83b02020d1a5ff,0x97ec3481b77468f068,0x6468a2c05e03488cd3,0x3498ad31a48]) (by decide+kernel)
def stopd8_30:=stops 40 [0x3f8406087d080da0de,0x18fe101871fc30406,0x484063b84064c7f701,0x7d880df0fe101851dc,0x10fa0c1365f0608112,0x960e3f8606587f0658,0x2b10c10fa781821f61,0x3ec344087d068810fb,0x3ec30c3043ec8b4304,0x3ec4443043ec64c304,0xa1f6303043ec99c304,0x4547d9a0c10fb0c11,0xb601821f6182263ec3,0xa3ec3048c7d920c10f,0x3e1f619e1821f61820,0x304507dce0c10fb0c1,0x60b12f8c447f56d1fc,0xc1165d8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 453 1672 [0x34a0348034585697d9,0xb17469501f7193cebc,0xcf7e9cbe05e834b834,0x376a4b15d1e316b07d,0xf34dc68e068c00f1,0x403c41a602634a0349,0x80d360d340d325302f,0x1a34e808780fc1c8d3,0x81956de34f008788f3,0x8d405810f069f16c69,0xe3478cf83f272755b7,0xfa06a12ec10f00f129,0x3c41a88641b5db8441,0x1a94f0d48586a325f0,0x83234c92fbddf107ec,0xd3603fa0d3e0d3403f,0xc34e00ff16fbb8d420,0xa706a600813ac4df7f,0x1aa00204eb1640cd06,0x1ce3550cd903341aa4,0xa201e05e83558100,0xdd11b080067ef986a8,0x980f02f46b04781ab0,0x70089929d31a356808,0x358035780898356035,0x3a089808f010083548,0xc3f380c2331ac44787,0xd87078d64196811a3d,0x589ee787672f7bf73a,0x3c6b306960ccf9f0e3,0x238ad8cc8de8f38c3f,0xe68d6e0d6c0d6a0d68,0xe1c0e1008a0d3a2cd0,0x31aac1a5c1ae0e7f23,0x9a35c84c5b5817a438,0x6c6ba3c05e877efbc3,0x73498b301c243fdf9c,0x387660f17ce34b0cf8,0xbc39c0e13cb668d765,0x31ab01a602c686e1c6,0x7a1d5b0e4c5b5817a0,0xe6439b0e69d300ba0d,0x9c0bd3c2f9f76a6780,0x2c6c000e106bf06be3,0xd0ef645afef0f74d26,0xd00e106c139d9fdc0b,0x101034c8e18765ac0b,0x7ba682023c361035a0,0xe8b03841b10871b0ce,0x8a43f86b906b502030,0x834d174504060d8c0d,0xa3648364035e9ce363,0xb010203651ce05e9e3,0x2cb9e82043ee070835,0x6ce21cc36683661e1b,0x5cd4102835b8102874,0xd006cf21d982500d36,0x6980f1b48b9686d106,0x286d50ef3fd1636a03,0x711b5887660f1a70b9,0xbd0eee3a1b601b5cd,0x8761c6da01e36c84c,0xb8438db673ed8b5a07,0x358edbf635c357150d,0xf021c2c299556fc9ff,0x10e0b3a36f036e8b6d,0xe004396fadea8b26b0,0xdc21d1b801b7c5a35,0x2e8cf6f8dc62d8dc4,0xe57d5c15a62103077c,0xdc82d478d5c0d3c5b,0x58dca]) (by decide+kernel)
def stopd8_31:=stops 40 [0x3fd70c0c7fc81818f7,0xc98ffe03031fe3032a,0x386063fc90c0c7b8c0,0x654317d6de3fdb68ff,0x98862eedc47f4431fc,0x4c7fb731fc30e687b8,0xfc30e547f860b52f8e,0x38ff0c3851ee187263,0xa5ddba8feade3fce0c,0xe53e3fae3418ef0c18,0xfeae23ff80c5f1f08f,0x17218bb0ff0c5f1898,0x2a3bc20c316fa8316e,0xe97d6f23fdbb8fe191,0x36062de8062dc308]
set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 327 1766 [0x12908a56f9d87b7cd,0x60d87422b39259d025,0x251fd160e820e2def5,0xe5beceb78116f7ab39,0xd5be74109097af7840,0x247458b0eca253e3a2,0x761cd63a94b3b374b4,0x3ddb998ec3d8c76d0e,0x93d268c105076c5a4d,0x67b87b1d30048461ce,0x448ce34595793ff0f,0xf60224167496dbf0e,0xb6fc381126a4350b77,0x550b05cce94dd91d25,0x6fddebb770b37b7124,0x74a8a57082c230a463,0xcee16628250608ea74,0x5e99ce943a569758a4,0xc1df65ed3b1db726d,0xb0f6db2877acfd5a82,0xb79da5b5f7bb6fe66b,0xdfb76eead411870220,0x73d43dadfab53dda1e,0xc381100dfdeedbc5ba,0x4f760204dbb77569f8,0x802595f716edffb6ab,0x6ab5bf6eee0569e881,0x20600cadbfe021174e,0x4f6dddfbdbec276326,0xe62575aa55bce5a083,0x74ae1070cdda09c880,0xd2ff083c4028ec88ea,0xe06aefdedf6f9c9479,0x7b7dbfb52aa672b52a,0x7edddb7dbf1e20681f,0xb6dfdee8084439a01b,0xda70f633da70f67b87,0x1098774fa87084827b,0x21c07034ea7a03e90e,0x7d]) (by decide+kernel)
def stopd8_32:=stops 40 [0x57218beb7b1fd26c7f,0xc747f5731fc27c3176,0x6e5f580c5d8ac862f8,0xc30fa97edd218bf0c4,0x8a8862f95d47fb7d1f,0x218bb0c1a65fde0c5f,0x4317d6fe3fabb8fe28,0x862fd79c7f5e51fc52,0x58febd23fee0c5f871,0x7e13a18bf21b0c5f2f,0x7023f8d3862ec30ab9,0x218bb2a70c5f5c18ff,0x317c5ba3f8508fe43,0x5d862ab2fc324317f3,0x1e0c]
set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 329 954 [0x7e793aaf6ef332b0f6,0xcfc70f6555b43ed078,0xc2027aac3f89ed070f,0xdaac3a3271a8c1a0c1,0x2a2abf6256ccbd1c24,0x1890b2af46fe368dd8,0xff368dda0d822bf8f5,0xeeaa8c4a34f5e26f46,0xc131a941a141c28549,0xb7c70b3d75e8e000dd,0x5e5dbc70c2d6871b0c,0x1c3471d35adf1b1036,0x2ce8d8e58c1e00f76f,0xd3a2999ef692870e2d,0xd900e200e1e078258,0xdd668cd1d1db438d92,0x61c3c30cd15078443a,0x8e243bac3c41c38887,0xba365038996b7da6f9,0x851b303bcdc38a06db,0xd871505b1db438d9a5,0x601c5c36c38b0755e5,0xd61c041b381c041c,0x48b186d107191c746d,0x5e94cfd0e345a59d1b,0x701c6c0f20b1aa8a6a,0xa3b6875b1b501b4c1c,0x4d80f24875b835199e,0xc7873871d21c3ca151,0xc3cb2eea8daa1d5591,0xbeadbf99951c7c75a1,0xedbc703168de00dae4,0xb2a36c01e703900e54,0xab233918c5189c1820,0xbc704168de20db24be,0x5c968722072125d8ed,0x319f6f3bb1aadbf916,0xcc1b68b7999c724072,0xe45559f1f6871c141b,0xf0de843dbcef1f0f6f,0x5546280538060a19ca,0xcf363a546731eedfb4,0xea438bfe276f3b17c3,0x1db7933b54706168d]) (by decide+kernel)
def stopd8_33:=stops 40 [0x2f218beb871fee147f,0xc5d89a862fd2b4317e,0xfdc48fe36630bd17b0,0xe317e486ccbf603665,0xfccbde5f8d98a2fc6c,0xe92ff32f897e8d798b,0x2fd1b47fcc8da5fe62,0x8e64bfccbea5faf9e6,0xccc5f88cc5f1cc8ff9,0x6685fc8cc5f8ccc5e8,0xacc5fe61c5ee61c5fe,0x6445fe6545faecc5f9,0x68c5f92cc5fb0cc5fe,0xdc68ff7163fe6145fe,0x181ea5f]
set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 230 1829 [0x8b25dad0f2a2ab2e2,0xcb777d5695db951234,0x57fcbb896c102009a1,0xe040897214803efdb7,0x25834a55b57fa294a,0xc9405c0502582351dd,0x864a5ed025800cb01f,0xbb23ab72812c1d025,0xb01e0bb5bdd025801e,0x812c00f015d8a7700c,0x200cb0280eb7a52ca5,0x5b24934997b2c0a019,0x66025f80d6113de806,0x2c18d5b4add2901ac2,0xd025850938adf3fc81,0xb04a26ad91df6835bd,0x6405a8a102585bda04,0xddf396756d90258977,0xf8bb5bdd025801f84f,0x4b003f0a1bbe79f01,0x25801f8bb2bbda7796,0x4f0f79970f250dded0,0xd0a4df0b2f65b24220,0xb0b258124cb0258969,0x480960993a49f29741,0xf8494454113a94fcb1,0x101fe1b7babfe65be0]) (by decide+kernel)
def stopd8_34:=stops 40 [0xa2bc907a95e1ea38bf,0x38b00be0af805f07a8,0x6f400852fae3c417c,0x71fc304403f8c088,0xc4401477121100ee11,0x3201ef002c4be5791f,0x17d7223f921900f790,0xc01cd0f757b1fc6560,0x70a3dc2d6017cbee3f,0x1fd71a8077abe8ff00,0x2f96047ff100be57f,0xf083805bea805b87fc,0x76017d7263fc044a8e,0x372fb6402de8402dc4,0x2fc546017cb063fc02,0x2f40]
set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 165 1874 [0xd3241df28b7ca203fc,0x35164dc6ff996c03bd,0xa2408b0408b0b66331,0x804c44826625766626,0xc47b4ff810e2defb52,0xc76810e2db3aded021,0xc5b3bed940870ffd95,0xc4c45847de7fca5021,0x7c8c3bed1fffac1e4b,0xed7d15c6653e753eca,0xc3b4ff81125d8853fb,0xc9fbb67bbda7fc0890,0xc089369dc0891827fe,0x8abca013ff77b4ee7f,0xba20ef95f543c96897,0x53ecef74044052c3f7,0xdea80c01c0440cd93c,0xfef345a2ae060164d1,0x20680cfbc55bcac57,0xf77a2914f93d3e4f94,0x7128eeb5bb54d938a7,0x6bc2ca24e252ee95e1,0x372add]) (by decide+kernel)
def stopd8_35:=stops 40 [0x9805f2c28ff0034cbf,0x5f871c02fee547f14,0xd63fdcc8ff72e3fee8,0xdce8ff7363fafc8fed,0xf8fe3e610bf043e65f,0x45e3fdd18ff7423fdc,0x409d95ebf63fdd28fe,0x7e084ecbf13b0892bc,0xbc857a013b2bc4ec21,0xdc4ed415f384ecaf13,0x97c45b98c44f87ee22,0xd65fb768fedda08bf2,0x162547f82c410fb04d,0xbf9c0b11fe0b1263fc,0x3778fedde10]
set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 123 1883 [0x5378772adce884529f,0x588a5297d2d0a7dc74,0xa474df6767717df0b,0x9d86ce8c42ce636d23,0x85b1399c1cef2edb33,0x14e838a6ad97ee3315,0x4d0091d97e155d8b92,0xd30066e4131a7402e1,0xd9c5da610284b59949,0xffe1f91c059fdafa70,0xf1d17eebe159fd4c82,0xda6fb3d367f43]) (by decide+kernel)
def stopd8_36:=stops 40 [0xfe208a8ff193c410ff,0x38ff3b1043ff1044c7,0x8beba91fd71ac477dd,0x5fdd58fe20388bff18,0x244a8efd588b70b9c4,0xdd78ff43116f75a3fe,0xce22faec47f09fc45f,0x7117f7663fd8c45f8a,0x8ff76a3fe20932fc3c,0xbf0c9c45fccc45f5db,0xe7b11767b117f88aac,0xb47b8b782087dddc8f,0xcab47f0455a5f8b782,0x7c117e8de3f8246f2f,0x459085f92a822fc4]
set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 145 1898 [0xc2ebf5de15ccfef0ae,0xe768bc943effe5a74b,0x3008a2fb6f228be876,0xeb0f5f6b9fed367e2c,0x2ed686e23baf8efaca,0xdf3281b73b45e451ff,0x8a77e3bb45f4317c2a,0x4ccf59b3bf37f54c3c,0x91ca58a6267e7fe52a,0x706764132841c5f317,0xd42ce1a3b049cc2464,0xc0d6fc8b9a55093991,0xcd031f90502d62f884,0xc13fe8c]) (by decide+kernel)
def stopd8_37:=stops 40 [0xf085d88f842fd1647f,0x88f95697e4aa10bf4a,0xe25f9508fe23e5425f,0x23ede65fb788fe23ed,0x47cbd3423e5fb798fe,0xf88fa22f447d117e68,0xdbbd1feeec7f4023e5,0xbf1fd025897e692c4b,0x12bcbbbc31fef047fb,0x97e2fa15e5fde28fe8,0xa08bd17d105fa598be,0xbe97f7923fde38fe2f,0x2faa0bf17d0992fd00,0xe15e1625fa5985797e,0xc7f0af39b2fc2bc417,0xaf1a92fce6]
set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 153 1653 [0xb9c1f2697ce0f066e7,0xc76d0dced62f9876d0,0xcd28ede10ede0eda03,0xced6763b98606b7e45,0x59d987730b9c1f2697,0x87aa3b900f1dcc373b,0xe797aee5e8bf30f579,0x9db8c8e2e6e797a2e6,0x9139375bb9e5d0f713,0x5bd6bb1dd0300fe180,0x9d99d6f0ddc6a67667,0x44f2dda570ddca8b7b,0x2d8eea00f61bc8c502,0xc3bb16f0eec1819a5b,0x3581cee6e6545bdcec,0x8776067c0bc0f90244,0x1ddc9b9d9]) (by decide+kernel)
def stopd8_38:=stops 40 [0xd47f0af6f52fc6a47f,0x2fdbdc7f0af6f72fdb,0x22fc2bef34bfbcb0af,0x15e10bf0af045e8578,0x45f9a0af2fc2bc217a,0x2bd317fc02bcbf0af4,0x7e15e1325fa00af2fc,0x74c5ff02572fc2bd41,0xa20af3271fef3c7f25,0xf8e2842fc714117e38,0x7c8fedf208bf301764,0xf04102ecfb047365fb,0xf0417698ffe0082ecf,0xbb4c7f9c88fe72210b,0xba3fde98ff7a23f840,0x5ce3f84f85d97eb]
set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 185 1910 [0x875e1b54d7b9d91ade,0x9e46e607373b1de032,0xb66ad837aee66c07b3,0x1ade1de41de030334a,0x69769b9d91819d8ef2,0x417cfaa3fa80bb01f2,0x3f6819d987792de1de,0x33603d86e419d9f346,0xf80ef60ef433356c1f,0xebb738cd6dbb22e58e,0x82611df43e297f1df4,0x559d814a1ade343f58,0xcc5e01fc7b9dcdcde5,0x574c77d1ff98a5bbc0,0xcb700fe7a58efc038b,0x78f9a37819bccaa4c5,0xfa86c0bb1535ee766b,0xc68efe0dc19dd35a63,0xbd4dbb9e4f8a541e2d,0xd0047803c0ee25b067,0x77f077e0f7a2bb3a7b,0]) (by decide+kernel)
def stopd8_39:=stops 40 [0x7ae3fdea8ff602ecbf,0x15e97f7b63fdec8ff,0xfe1da4b25f95ee42fd,0x98b8fe1da62e5f92c8,0xda5f9578fe1da55e5f,0x73a5f876aff97ebfa1,0xbf041da5f9ce8fe1da,0xed2fcd07697e1da10,0x7e1da88bf0ed545fae,0x4b25f876e42fd00769,0xec023f8b0dee97e2c2,0xc58421777be3fb7d8f,0x8af161545fae1612f,0x7f3251fc9ac215e4d6,0xbf085f820bf2fdbf4,0x682fcaf]
set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 212 1921 [0x4fca55424d83e2353f,0xfba1e4fee55ebdc8e7,0xf23901326bca1caf47,0x9013213f30cb5fce01,0x990820c587ce4f2e1,0xfb934df2081327383c,0xa6ca583cd970264207,0xf2865cc8d648430fac,0x4d0264472313c42f73,0x901062c3e7d7d861b8,0xa861bde65c3c1e04c,0xf73f108079984d6594,0xbfc96cb977b2e5f996,0xd247668fe7b37dde7b,0x67c0fb9ce939ef3271,0xd298652e6f987420f2,0xd3ebc810a11d02e97c,0x738dd1d3c300821413,0x800c307abcdf008214,0xe56c91ac9881eaf042,0x86012797987af22797,0x3c842683e5c802e365,0x3974]) (by decide+kernel)
def stopd8_40:=stops 40 [0x22bc2fd515eb82fcaf,0x17f90af4017e5785fa,0xec0e17e5785f95795e,0x5e17e64a5785fb0495,0x95e17edfa5785fb7d9,0x71045f85f842bc105f,0x87d822592fd1c47f4,0x4b70d7041aa7b820d5,0xdfe3fb7f842fc35c35,0x5422a3fc64c35421fe,0x7f5c68354ef60b1fc3,0x21aa5ff80d52f9834,0x96e1721aa5fa398fe2,0xf1fc35512a3bf506a,0xaa5fdf08ff40354b76,0x1aa5b86a84997e1e21,0x102065f5f18fe27e]
set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 192 1950 [0x816b95dcc930cb4592,0x1eb2eb2481da40489e,0xc052f73f5094300b30,0x868ef77fb849328879,0x40ed09d3afe7227945,0xc1e6fa39861cb97390,0x288e4ae503b430b05a,0xebc9f96bd7cb0c0207,0x435b1591d7c3571f23,0x6812d13317feb22013,0x9057c45466186b63e6,0x34df0264e7591361f3,0xb3a4ac4fc5c683e5f9,0x440250f2d117d045c6,0x430d1459e4b69730d6,0x28c386623ca18ad8b8,0x616b959e5045c2978a,0x5794bc50450c4d1fe4,0x5c5c8044274b4795b1,0xa5a3cac8b802627ed9,0x6c4bc51a4b44a1b7f3,0x1d618806f64b45]) (by decide+kernel)
def stopd8_41:=stops 40 [0x5e87785497e39e209f,0xe827cc05493e1de152,0xc07793e1de14a5f854,0xf87782107f877e827c,0xcf8fe1de68bd39f105,0x97c803bcbfa41de5f9,0xa3105b9d0882dc408e,0xe84292f97eaaa209f3,0xf27cc12f93e10a4be5,0x94214bf171105fe825,0xffd010a4f9808527c2,0x7f1010a10ff0420214,0xc5c47f1710852fd1e4,0x14bf085085f820852f,0x9a0852fc214717e302,0x117a10a88bf3410a5e,0x520852fc215]
set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 169 1980 [0x8ec58cadb6537b43d5,0x284f2eadb657fc9c5,0x3ba0230f32880c1099,0x483eb084c32c811509,0xbedbbb6ac5b79d6f00,0x3f624e38ffd8ffda2c,0x7c337b13d5b1632d4a,0xc0e310a0543c1b6d90,0x8512bc9b004c3a1c76,0xd6a20b36db2971f02f,0x9c0d45a30a544af56b,0xa0601f3adeb03886ef,0xfec955bca1d1b7fd44,0x4deff95ddb366e2ddb,0x86a3733886ffcbb419,0x681b3c7cdb103ba083,0x1f2041c34d7fd45a53,0xbe431023e4151a8c25,0x41c2f]) (by decide+kernel)
def stopd8_42:=stops 40 [0x82fc40bb97c80214bf,0x32220b7102165f8d58,0xa4f89e8827c40ae96e,0xc06893e14ba09f3014,0x6897f7ca3fe80d127c,0xf401a25d8688e2fc60,0x8827c344515e48344a,0xc16093e1fa5825bdf3,0x9f301fa4f960e827c,0xc417e1fa3041ee1fba,0x7e881473882eb2fc9f,0x2f2f89fc7f0fd185b8,0xe64e20bf475105f882,0xc9f1e333b2defa4413,0x81e327f419d93e60ce,0xe103c628e7d03c64f9,0x3014620d]
set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 144 2007 [0xaff988d938e3e6971f,0x32d7826e364a4c45ed,0x26150b866f697d5b16,0x40bc31f5da5f5c284,0xf1d4bff2558024140b,0x87040871f0d03a9d5,0x883f0d7c55ef97c544,0xb17c894deccaa01f82,0x1608a4902844a7e2a2,0xfe7a10a863f1ffd144,0xfc03f3d20480281b47,0xbfde5db4d3fd7ff568,0xb83fde4df6e9a5b4bd,0xf6655b124d64f5db91,0xc3c1b684428120f866,0x19e33afd74c8142004,0x25fb2bf550]) (by decide+kernel)
def stopd8_43:=stops 40 [0x4bf477105f981170de,0x6f882ec37c417e21c0,0xbe6010837cc4c106f0,0x1c6f981820df302021,0x70137cc23b8837cc08,0xf8836cc06f8837cc08,0x90833cc0858736cc06,0x9f30209f3020519e60,0x9f30309f30109f3008,0x9f30389f30d09f3120,0x9f31489f30889f3068,0xe61813e61013e60234,0xc60511e60513e60911,0x21be0846837c5e4417,0x681c6f8c11a0df11a0,0x11a0519e4846833c4]
set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 264 2034 [0xd4de93f1da9c3d57a9,0xd2fab8eee4f56ebbae,0x6feabd9bc7e51f58ab,0x6bf336c649f104beba,0x129dbd4ec4ea62da3e,0x38acd4d72fcdd4440c,0xeec06c85f6d2d81b21,0x4f1963b5387bd2fb6a,0x6d695a2ade97f193ed,0x12fc69bfbd9bdd2eba,0xfcebf4a2737260a7d8,0x5bd66603f951a8b321,0x9605a87e5afc495f8d,0x792096091081786be0,0x3f04b42d75f80a592b,0x52102f0616a2dafea8,0x7dc5b5487e09680608,0x240508517d5435fe50,0x64bffa203dcdb92070,0x44d99d5220a9a96a41,0x9a030410580fbc2028,0x847a20b89dba04a463,0xa104181ea6b45902,0xd820d0490284d4419,0xd03f027fea20e097a2,0xc4e44085241aad2841,0x2849fe050981211d4a,0x142240a128220f090,0x67fc8955bd083e07e2,0xd7e9b361251d4c44fc,0xc11503fb53b03e38dd,0xcf1f47564e9ae6e0,0x842109ad80cf08420,0x88464ff6442211005,0]) (by decide+kernel)
def stopd8_44:=stops 40 [0xd0d09f91a09f19a09f,0xd0889f35a09fd0389f,0xf3cbed0289f61a09f,0x462071fc3028c41fc2,0x462051dc4828c41dc1,0xc3f84722fafac417c1,0x1170ee117071fc3045,0xf826c72fc45c147712,0x27032fcdd47f375045,0x143f8123c97ee063f8,0x2021f60840cc9fc084,0xc602107f821168ff04,0x8ffe00841fe0840e3f,0x40a3bc902107782109,0xe8b610bf0423e1fe08,0x11747f45d085fa2d8f]
set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 224 2090 [0x821a173e06788f5b,0x73606794fbb25b033c,0x8c1e96de7c0206797,0x65f40a40cf008c12f4,0xe4b59b04742eb0474d,0x8428b2997e5f00f221,0x30102306a614dd480f,0x6120810a204b540902,0xd370c44bff2fc019fe,0xd74eacbd29317afebc,0xf5f02f8f017c722120,0xb3eb8facce354d6274,0xcb61084f053fae9791,0x480d653efc9683ee35,0xff53bbf7ab2806b2de,0xf83ee137b1a68e5cd1,0x9ccc1574fe6724bff8,0x134b869f2d50d3dfc5,0xe7269fc2ad07e00781,0x7e4a7c18f48ed574f,0xb2fbb5f81fa01c5e32,0x6145907ec262f1ddf4,0x1cc30180884a03f850,0xb8442601fd24306275,0x817cf9d6710b863f50,0x369faffb6946f8507f,0x338d58fb6744c3f]) (by decide+kernel)
def stopd8_45:=stops 40 [0xf088810fe2b11010fe,0x87f86188087f88885,0x42021de202263fc608,0xfc404f87f880828ef2,0x78808b2fefb47f1d11,0x1073c81820f71017a5,0x52f98547fbef1fc90c,0xf3d91fe40814738819,0x21a1ce207343defc47,0x2d4bebf31fd17c7f24,0xb879882bc334417e20,0x416e2070a39c40e147,0xbe3fdfa8ffb0416f40,0x3f84f882fcae4417cb,0xbf159105f5fb8fe376,0xb020]
set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 302 2057 [0x4251e8fce9454ed1f,0x3584cdc0fb8afa604e,0xd901ace6c426042580,0xd2134202e00780d647,0x109e109c5302708fa,0xa47884a1c690a210a,0x8531ad5ebad0326731,0x2d0646365c854084d0,0x5de34856085515ebad,0x84b174a262e3e4270f,0x11d8fc8530841084f0,0x87390aa10822e95f3d,0xaf9e88e908410a0109,0x44ba759c0e90842174,0x972af9a973a262c521,0x1aae310ae10a8108a1,0xb51f4cb59b9b0fd667,0x6c7f3d16af231fae54,0x21648fe3e4150442c0,0x4cc5bf21686716ee85,0x2afa283f223f20a02d,0xe420c42fe974a8beaa,0xf48550846085b1bf20,0xe7a4edb7242c0cabd7,0x48fe6f6655e7e6a8ff,0x5f3d137f1f20ac2216,0xc7e3f211c21708faef,0xf18fb242e968fd9c6a,0xdbb163f5be2d6ee3f6,0x7d32d61c5d77ccf1fe,0x7e2e3fa68b58fe3f6a,0xfc85e05fa6882c0b6b,0x6a862ea2e156d216c8,0xf40749f4d07e610521,0x1076106418d4bdd46,0x1e31ffa6882d0be909,0x8fc3d5fa6882e3196b,0x8bff595bb835f299eb,0x97bd72faf75627571f,0x5600f0084917aafa29,0xe2ffd6556d89eaddc8,0x2f35697d5c7]) (by decide+kernel)
def stopd8_46:=stops 40 [0x7f63fdfc8fe20514af,0x5f856882fc41c417f,0xe20515e2024cbf0f11,0x105f871882fc41aa95,0x22f14773828814776e,0x708147787188147788,0xd882faffc7fbfd1ff,0x8fe2055cbf09d105f9,0x2bca9c417d8063fe00,0xb47f8a782087d8c788,0xc6b47f0435a5f8a782,0x871fe8fa3f8247d2f,0x861843fc484117e29e,0x3fdc1c7f707085f8a7,0x85d890842fc53c604,0x6191fc53c22cbf1c7]
set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 218 2079 [0x7e9e4caa77e8a2d63f,0xfe7afa291e4b6df454,0x3fe3ffa28a58ffb147,0x3e4178442d1f2d7cf5,0x5f1bff96883008535a,0x163f2180f8e897f148,0xdcb2cab1ffc745f5bf,0x5befd7c15621845b56,0xb2f56fbd51fbb56d1f,0x10c43ff67eed2aab2a,0x219067674cd2f290c6,0xb390cc23f8d0c86525,0xe7a9d1c865086201d3,0x6484f4e43402f390c,0x8e3707a721a4964310,0xb15582202390c62386,0x4f0c863011009e9e51,0x358ac869086a1c3747,0x90cc1818a6d3ca6864,0x843606815810d653b3,0x457f390c42bcd66436,0xf57b31b140ac0d032,0x597ce437843706b86e,0xb3980c908620d5783c,0xd052188f7381580357,0x1bc21c0218807abc86,0xc871006701eaf05342,0x156c6ece43910cd959,0x16c5e486e2521c4]) (by decide+kernel)
def stopd8_47:=stops 40 [0x52f4484617a24230bf,0x3c334bf1c7185f8c4b,0x717a24238bf6171fc5,0x1ce125b8e38e2fc484,0xf1212212fc4846b4bf,0x1fcbf121c052fc8847,0x7f80e3fd21212fc485,0x35a5f8e3d22ee925a9,0xe38f8125fb0d8fe38e,0x3fb858ff81a3fe058f,0x8f7842fc7bc117ec3a,0x78fe3de38bf1ef185f,0x5e44638bf223185fe0,0x8223f94b8e2dc88c51,0xc2cbf70d1fdc34117f,0x820449f609]
set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 178 2161 [0x56dc68bcad8a0cde65,0x33672019c30ba5a451,0xc6c42281585079bb71,0x8a056141e4ac20116e,0x534e0a045e522dddd,0x103240629b4f2dd985,0x8abc1e29bce41a7221,0x19273904190d819211,0x9c41eaf346c5f1288,0x9946e0d5e811b340c9,0xe2f2212090b7628337,0xeef7228ae27562f9c8,0xb70a65b47f5051c6fc,0xe5804c0cda7064af9,0xbf165b4df228b366f2,0x7d0554112cb0a01215,0x70febd37d96c2edc53,0xe5cc0549e06219ba7a,0x13ff6ba68]) (by decide+kernel)
def stopd8_48:=stops 40 [0x1808224ff0568224ff,0xe008224ff0438224ff,0x428224ef0411298ff,0x1127fb878fee1e10bf,0x98ff1810224ff0c308,0x4c7f0828224ef08112,0x2f4224af08b0892ff0,0x92bc334224bfc151fc,0x5c7f1c28224e70f308,0x2ff0647f09f0892ff0,0xd8fe28a11257d8089,0xfc894d17a31e11257e,0x284697f48894bfc1d1,0x7ec0894bf4044a5f91,0x5c7f09b1972fc89451,0x2fc7647f09b1d92fc6,0x52fd88c26cbf09b621,0x9b62]
set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 171 2174 [0xac99cc06e9e14bcce6,0x3f00482288482f7c0e,0x521a089007c9e9b57d,0x79f0a2f209f0412081,0x17530c7fc8be1799b1,0x76dc027413e044c1bf,0x362f91dcef3d4fe9bd,0xca1b8e8b2f37276b56,0x8aaf8d7fcbe31fe759,0x204477480ce08d97e,0xf3887c8e8dafbf21b2,0x4b2020427eff9a4c42,0x19c1bce4e04080fdf9,0xc06d08081183ce0ee8,0x362f9c20409cef2503,0x6d086cd0204207b59a,0xc1b283e6e04080dac0,0x96b62819c11a8ee819,0x72819c5dcbda067001,0x23ab]) (by decide+kernel)
def stopd8_49:=stops 40 [0xf09b0a92fc26ca8cbf,0x9b2fc26c217e0826cb,0xe136d0bf901365f8c0,0x365e9a09b2fc26c717,0xc26d117a13688bf341,0x97e13611a5fd209b2f,0x9b145fb009b2fd004d,0xfbc1f2fc3ec65cbf0,0x1f65f87d842ed89c7f,0xdd007d9761f638bf18,0xc0c117f8423fb888c2,0x161fc0865cbf3031fc,0x12cb47f825810fb045,0x1fd184217e0960e3fc,0xfc4585f445810fe461,0x1fc62c087f861ac087,0x201]
set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 293 2191 [0xa2196a1b0dd20338bb,0x1fee1eaa4d96f455d8,0xa06708dccec1340811,0xf67020490d7e6f383b,0xfc819c18d5b7a681f1,0x98e7c1adee819c2df3,0xbe72ceadb35fcbbb02,0xfb064377740ce0abfb,0x3fec830ffb2afde9a8,0x2d9c80ce1ebdfb4fdc,0xce31cbafe591d4d7f,0xdde708b413b5fcb148,0x7491d980f423f9ecb9,0x12d107817a24a47dce,0xde0a05e808e0422b04,0x480ef04570eba5901,0x740ef0ce351481de1,0xd6422c8040008e022c,0x47294cb7cb80820cb7,0x40db0428e22d1292b,0x3e472702a86b1b1618,0x21b3d146d62febcc6e,0xa0067e4720ca0dafbf,0xa089059f7e41001f70,0x3393ff0800674e5cd2,0x111c55938883298559,0x9cf015248b3379c20,0xa04080f6b346c56604,0x2675ff383e6f5f8d9,0xfcb9fee1001e211027,0x1e04e0cc6c1f601e8a,0xf02706bafc6c807a0,0x312893320b8d5a03d0,0x3398944842e3605a67,0x20030252d88b64b02d,0x5b2714a31408]) (by decide+kernel)
def stopd8_50:=stops 40 [0x47f903161eeb022cbf,0x1eeb123f8caac2f98b,0x85aac2f8a947f5839a,0x65f2c1c28f70cd585f,0xf41616e23ab0be5820,0x107585fe118ffb1616,0xc2fd60bb97c15ab0bf,0x45eb0be581265f878a,0x251ff72c2fc38d617e,0x1c5f8c3cf2ff09c7fc,0x2cbfc2b1ff0a47f3cf,0x9220b2bc82c717e308,0xf7903028cf720b1457,0x3dc28c604be243028c,0x3bc28c70a3dc28c734,0x51f82f971a0a3]
set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 162 2208 [0xe845c26e46361933b3,0x7ec916a7591681a57c,0x174fa2b99afc8b40ed,0x912ec8b608b52bf1,0xac7ce8082088b808b7,0x8bb148b600822bf22,0xbe7562afeec522e402,0x64561762917401220d,0xf99eec53b810457e3,0xbf1445e1f3a66462e1,0x88be7d8fc8455c8b91,0x2301e1afc9f5ff5928,0x6bf73388c23de0d7e,0xf4948bc04633e91766,0xabf119047614716722,0x5f8a8c8c008bf08be0,0xf4d291860a46104609,0x5407f29e8f14c6adca,0x7f08c4007f0532a6,0x18c232314648c408c5,0x46380499ce24621c9,0x7009308c600930c059,0x9d2314e76abddc1c8c,0xe48c811f28]) (by decide+kernel)
def stopd8_51:=stops 40 [0x5bea0a32dc28c3fcbe,0x96e1468951de106146,0x62a25f6c0a32de8051,0xa30d32fef05197e14,0xf0e30a32fc28c524be,0x68ff740821f7b828cb,0x1d25fba0e5047fba05,0xa3f823052fc3a47f04,0xba5c08ff740871fe60,0xeb045f9c045df6045f,0x87fba885f3a8810fe0,0x85fba193087fba0c30,0xee86043fce9c7f3a70,0x810bbec10bf741151f,0x1fdd04597e1d610bf3,0xef6185fba9030f758b,0x76185]
set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 254 2248 [0xb20c038003e9364f79,0xe946404182c1c09300,0x25654e5312b2a74cd2,0x60836b17f5e62f238b,0xa4c42f39791c82811b,0x86e568e99761e7f8b9,0xa362ab257d1f028c5f,0xad70f42af88da13b5c,0x8e4acc34d2ac834d6c,0xb58becf61303bba9a,0x11bd79dde2711b8472,0x8846e576bf7702d7c,0x80c5ebf2dd4d6936b0,0x6c1f3933a7cfa64041,0xc06405c0b4b9c0830,0xd311674c5938195302,0x4186988f3f9f9cbc4,0x34dc0d6f3dac58d8a4,0x9f9e6e3775a64e074d,0xc7ce190f381060317d,0x1f7502d6a11bd51cd,0x10814e0d9848dc446f,0x7217a87e6b9c34d693,0xeab6b51e54c6d9836,0xb677dbeb4c6e511c01,0xe4d775356cc9460418,0xb7b723755b23bedf9f,4]) (by decide+kernel)
def stopd8_52:=stops 40 [0x617670617e30594bd,0x7c1d630bf744861ee7,0xe41c2ee4762fdd0ca9,0xe87343dd6347fc2d1f,0x5a97c71a177d9a17e,0x717f85e3fba0cd2fdd,0x717670717fd8717bd8,0xe1d638bf743851ee70,0x74b8d1deb1e3fa418f,0x75e0be3868bbec68bf,0x8e17ee8404bf5dd8bf,0x1725fac88feb8e176b,0x8fee820cb775a8b774,0xffb2a2fdd225477ac9,0xe2a2]
set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 244 2286 [0xc32b982e1d4196ab6e,0x98252edcb511c45bd6,0x50b840830805804720,0x47300f70b5308503ef,0x23a1f65ea4e64026d4,0x23a9b7732aeb416402,0xcbd59310106587576a,0xcdb4eec0223b1aedf9,0xce54c9376edbad3023,0x4f5bbbb10edf5a7764,0xdc083114792491bbbb,0xb0643a96dd3add95de,0xc0538962e53111dc50,0xa70847836e501d6ec,0x223c846202c09dbe04,0x8c0ebc96a600aba05c,0x20c11ec87f5aa0111e,0x7c3996ac3f6e09a890,0x17d37771536402f44,0xa7b74e59328b241022,0x18c5cd628111f42db2,0x993088fc5d008840a7,0x69814208fe13840a70,0xb6fee54e507b6616,0xe4ba3289021895c848,0xe51208034017d3775f,0x22810106108edb05d4,0x330b8602461509ac8,0x17594657]) (by decide+kernel)
def stopd8_53:=stops 40 [0xa816ee8474be38a8bb,0x6445fe188feeb616ee,0xa4bfec1d25f9c445df,0xbfecc725f8f48ffd87,0x32b2ffb31d97e903d8,0x7e757d8bfec9065ff6,0x7523ff63a92ffb31e9,0x762ffb04697f4bb17e,0x762fd8762ffb642fd0,0x331ffb0a2ffb462fc9,0x1a5fd21652ff0d47fc,0xb2e42fd00b297e2ca1,0x17e48594bf602ca5f8,0x9ca45d8b28a2fc5963,0xe82b4bf7420e5f]
set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 206 2328 [0x389e612944830c2c12,0x9c5362428627109081,0x5024f96213093c0f20,0x5a91b2c04486150090,0x6962d691b9f1e783ba,0xe3cfe74d14f3e8c4da,0xde7d4883dacd1b17d4,0x4aeea6cab4d454c46c,0xd91dd6565cc7500cb1,0xc500ea6150dddda7ad,0xb286252e1ea95d9b2,0xb27924ddba60196816,0x808319e9ea5224f00c,0x5eadfe58106535a52c,0xd4e901061438c58926,0x731178275204192c52,0xcafb5ab1b17ce476d1,0xd3a7f49ccf2eb4dcb5,0x37485f7b2aeb2f4c7f,0xe2bfd270b2eb2e526,0xf4f04848800830da89,0x2709088d93389124b4]) (by decide+kernel)
def stopd8_54:=stops 40 [0x1e25f9c08d2ef0dc7f,0x23f9bb8fee824cbf74,0xc85daca8fe71017787,0xd2fc8147f381d25f9c,0xece0749766f23f9c18,0x634bb3840a5d9bd9c2,0xd93c9c2ece2cb97670,0xbb9767166cbb38b325,0xb38b3e5dace9c2ece1,0x48e176c0e17670de4b,0xeaf17e705176723176,0x23f920eb2bdd06997e,0x8bf741c65fad18feb4,0x3f8758a2bf0ec7f75b,0x61f8ff87a]
set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 192 2364 [0x10609143249f04667,0x11928412821280127e,0x6af3312883848b0943,0x7f250c250012306ffd,0x3bbc2470cab2f891a3,0x7e7f8ed68a3bd928a7,0x11c48f26d925187534,0x4a41af3928e789c492,0x684a604a584a504a48,0x7194947094e35fba4a,0xf6c931250124c5f17,0x24a8f68e0859ce4a7,0x3d7a24a81ce4a7824b,0x7dd25482544d51c947,0x9c991253c251c125c0,0x1d4449935126047102,0x9a0956095509540953,0x412b212b012ae13644,0x7a24e1a893601e612b,0xd5257825742570256c,0xc960095f192624e8df,0x9620961049e00fb1e,0x711284655d44a0049f,0x9653512882590258c9,0x1129495cc44a309660,0x20c312c6206c24b39c,0xb2141129825a425a00,0x44a8008524c44a70c4,0x90125a8020c12a4770,0x7092d80a8cc4b284b5,0x8889564ff14c4b3061,0x5dcd25b432db]) (by decide+kernel)
def stopd8_55:=stops 40 [0x9c1fe082383ed6947f,0xee0ff0e504e0ff056,0x702707f821ce0ff041,0xff6009c1fe091383fd,0x382fa204707f028ce0,0x4c2383fc30c2383fe2,0x302383fc4442383fc6,0x7f8454e0ff3411c1fe,0xdc17e123383fd80470,0x2431c1ef206383dc22,0xbe1cd1c1ee32ae0be,0x85383dc335c17e16ae,0x7cb8d383bc315c17e3,0x5cb82fc405c17fe1c1,0xe0ef083705bea705b8,0x252e0bf11d705f2254,0x1b1c16f41c16e]
set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 177 1196 [0x3c0528af57bf1347e2,0x95e3f2ddefdb6ac01d,0x5f8eabd7cf6ef5dd92,0xfbfb6d5ddf35bdfb6d,0xf07830210fd2b525b8,0x804b780420741f3ec0,0x498b007407e7b35c4b,0x7e7b35c2d9e0defce3,0xe0fcf6e34583f4bdd0,0x5bc062c9711acd77be,0x2103ace99dd7525c02,0xc04204b985a92e4230,0x5f5aed192e46a76df4,0x12325ccd56e77db66f,0x46b41f5b3fb6a0260f,0x9df7f5b6c0843925d0,0x640f6fb6a1ffedbeda,0x13c97411bd25c4465b,0xf7714ec7d6d7eb0108,0x6e0807d008426c96dd,0x1ac9]) (by decide+kernel)
def stopd8_56:=stops 40 [0x82fc2b5c17e20ee0bf,0x68ee0bf093705f878b,0xb82fef382fc615c17e,0x7fdce0bf0e3705f869,0x245665fb02b32ff104,0x72fcacc517e56718bf,0xc990cbf641e45ff224,0xa3ff23ad2ff917697f,0xff26472fd917917e75,0xc6722fcebc7fe475e5,0xf90e2ff9342fe4722f,0xf92a2fd7722fcd722f,0xc9722fd8722ff9222f,0x898e2df90a2ff9462f,0x3258fec923fb]
set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 212 1203 [0xb8a02107a40f620210,0xb00e8d6db6c08411db,0x1d808404b72c042025,0xc0a4ba9ef65597743d,0xddf768d9455716192e,0x20cc5b17dda25dc351,0xd7bb44bb92fdda25e0,0x92f40dd6e592f233ee,0xbd12eed6f77ddaa7dd,0xdda9641a14fbb14ee4,0xe90f25f0970f5497b3,0x56f2d925f825f0964b,0x3044b2604260025fc6,0x793044b2610260cc79,0xf3eed18d5b2614e66c,0xc1adeefbb441a8b7cf,0xb6ccbdb77ce5930c1d,0xdaa781365df3964bc8,0xdf3cf9a5d3eed6f77d,0xe7bb477026c20d8a7d,0x92e5b3d57bccb87930,0x4bf8cade5b24bf04be,0x26282614964c484c40,0x4bc1eed4b7bccb262c,0x37098e098d098c258a,0x26c264026186498f08,0x264cf7689921926440,0xe01497b06e04d92c5,0x285df204786bb261c2,0x799b92650265032d93,0x132a5d6]) (by decide+kernel)
def stopd8_57:=stops 40 [0x32bc5cc717e305ccbf,0x485ccaf1734457ae17,0x970f72831fc5cc515e,0x3865c37c90cb87bc81,0x606e17cc9a3fe218ff,0x147bb098ff707343dc,0x7b278ff3ae0e37ee0e,0xf170bec451fd71ab87,0xab85b87fdc2f99447f,0x3fdc44a8ef083b85be,0x8ffb2e16f42e16f88e,0xbfbd70bf151b85f624,0x149b85f6258ff7034c,0xeb85f871dc2ff1347f,0x265c27a75c1467e]
set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 149 2454 [0x53cc08285d6b608286,0x13d935129b820a003a,0x7848f5b30932441309,0x23c2023c20ca9da04,0xf165a3b01e4c47de41,0x90407f010d009b0808,0x8a6242b809b1904344,0xb75a7dd83300502047,0x98408f36811e2d1577,0xed87937157023c94c2,0x10093882902c4259e8,0xb06e04d8c811810353,0x7fa08aba989394c409,0x3663e5023000884fc5,0x7a76204d8423c9e881,0x98b489d894a662e391,0xc408c33f3198901361,0xc901360a62204d8748,0xf065f54a824294a463,0x210230a0]) (by decide+kernel)
def stopd8_58:=stops 40 [0x27e822928fe3d709b,0x1143fc1142c7d82281,0x3822dc31c1143dc31c,0xe08a603dc114c07f86,0x19fe37a08a1fe0b016,0x1143f810b197e08a0b,0x114087d8bf942f85fc,0xf86b82287f8ce942fc,0x2d1fe507c4bf0d7285,0xfe19650bf2968bf045,0xb2fc394a17e1ca08a1,0x10e5f822810e7f941e,0xfca08697e57650bf28,0x50ff045071ff201143,0x1143fc114447fae04,0xf822918ff2408a1fec,0x2fc5fc1043ec114147,0x17f19d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 402 2479 [0x73093c090892408c15,0xe183ba050801864be4,0x5e0f0967b4818658d2,0x6c4cd294886585087a,0xd3f903c6599cbd414a,0x79897d6267af10d87,0x9d98ade02545a4211b,0x3f839dcdc026db8b7b,0x25450903d24340e87d,0xd0918cb02949fc03e0,0xa00f06bd20f8962669,0xc1a814a10b0d36f014,0x2d8bce1291172c8203,0x916befe5f35f7e0fa1,0x45cb4707d4f59c3372,0x2830bc2e5887181f42,0x1918f398892397a1d8,0x7f1381b02392350d86,0xf2197211300c24b2f4,0xcd6f253e077466a17f,0xfe10312d91d9cdc59f,0xfe409430a1406d7dfc,0xb609d4ebca44ec55cf,0xd18414016a4bb23c3c,0x7e21ede50c33050c6b,0xd11b560e2dafbf9fc0,0xbdc59bcfe6351028c3,0x4203f099533940529a,0xd9d3908a3f8594ff2d,0x5f430a1c5a10606d91,0x793311406d0f455a86,0x78471bb77f7404209c,0x38b1befe7f6b96a102,0xfe43610686dbc8fdf8,0xca5a7c16b17947df94,0xe8f62f3861851077ea,0xc9c4b450c55838b970,0x8f5db8b462e5c071fd,0x8d84281b6f13a3a64f,0xfe27c7aedd1b5f7f3f,0xe1e1993e03f10e50d3,0x7d204f04d70f2fa1a7,0xffc410110c28921e1a,0x569a81de0bdaf0a289,0xc28b3bff4a6a42032,0x3be6bc28c0bc41021,0x3295df2fb821028d4d,2]) (by decide+kernel)
def stopd8_59:=stops 40 [0x22fd94c117e2ff68bf,0x9945f02199947f1498,0x5f84945d820928fb19,0xf897e1af28bf19d94,0x45f865ca2fed4a2fe5,0x21e517f287acbf0e59,0x8ff9421a5f95dca2fc,0x7ca2fc14a147f92052,0x7f8a728bfc51945fe2,0x8ab28bf2931fca4e51,0x29a17f22517e32517f,0xba517e6a517e3a517f,0xc2517e8a517f29517e,0x4a517ec2517f29317f,0x3e517f28517f2a317e,3]
set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 318 2539 [0x8f969855674d620244,0x8e0ee12cddae5ba998,0x2cb803a92ec723e464,0x7509e5866e28e5e86,0xf87e275b0c59800c30,0x774f017403ba3bd9bf,0x412387ea6cd32c3870,0xcb61a3d8eebd5b5815,0x3f06b2b46404d12b07,0x8154591defacdc5860,0x8604f0ac91f89ed9b5,0x9a38dd80422ea3b879,0x1d3a3ab4650d3e95ed,0xb13ab0d1bdb3b23fdf,0x97c8dac0aa2197a527,0x41df15fa557210778,0xc0aa2d0e53a2da550c,0x183b8586e1d99cacda,0x32727bb53971b819e1,0x6b02a880c30268959c,0x4ab61a3d8ea3d95923,0x65605d08e02efb0156,0xa2c8ff75e7f98603f0,0xed291d5a36f6cdac0a,0xe05510c09e15b85de8,0x4605508e3760108ba8,0x3104650c9832818833,0x2ea3ab031002a8e450,0xfab0d1bdb34d91c042,0x18db859abe4f0c9eca,0x1a3bb8feea8dac0aa2,0x419f0e94b607783ace,0x181542d77a5593048c,0x77c3b2abb0b2fdd6,0x6842b331701271068,0x5a4aca51b27]) (by decide+kernel)
def stopd8_60:=stops 40 [0x94a0bf9d28bf95f0bf,0x7e0866421f60995cbf,0x5f82199b47f8ce8cc9,0x1fe1ca08664ff199b4,0x1f6b810cc9fe086647,0x9f61ae0821f6086742,0x10fb056821f60820f8,0xacfb0e50410fb04196,0x10fb0410e10fb04107,0x10fb0410434fb2bb04,0x82463ec902087db004,0xcf0410fb041051f60,0x3ee702087d8209f0fb,0x8b2ec132c97e08228,0xae08674f704cb65f82,0x19633a5f86b8ce96e1,0xff04e2a5f8ce84397e,0xe1ae3011ee1ae08434,0x1ae0931f]
set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 326 2566 [0x159566055028b54ec3,0xa5867495caaf938344,0xef889eff834633955d,0xa6017ff2e697fa5806,0xe3a6022802589629a5,0x5605282cc803f0c625,0x22801f83abe20489e,0x95ab88b34013c4b5a6,0xaca1c09e15c380fc17,0x8ab3430727ff2f29bc,0x5d7f85937fe50fd2b8,0xfff4a6570dff9805d2,0x53c0d521cae624c593,0xfe0f0cc03992d3f859,0x98b7ff0ca52f398ab7,0x505f16ffca5c8ceff8,0x791262e1fa556ffc0d,0xb9a5260ecc98bc7bff,0xd2c3080897262c9ffc,0xc42030bde67fe4c59b,0xffcbdeae5f3ff75293,0x98b7ff0fd2cb8b264,0x262e5d2afd2995c204,0xaf416729d7a5510814,0xfe4064052d2ccc97fe,0xcc85812e189ffcbb37,0x8b199334bd85ffa52,0x5fd79adea0f049cb98,0xd3c8d68baf94e46ccc,0x3d791a56b108183405,0xd46e2ebcd44598583c,0xf99c194300f85cb351,0x403a73781cef6e46d7,0xc474d6f0bc7ac3301c,0x19841f3fc8a6955d3f,0x2ba7cb0081ba4de]) (by decide+kernel)
def stopd8_61:=stops 40 [0xd705f0f70d76008f7,0x7185bb8a8fecba08bf,0xec138b97e1aff0b70d,0x7c4f7665045f898822,0xfb8b8ff687c4b70568,0xed1fe50a08bf047125,0xa1eb3fc32ed17e0832,0x2b421a7f843da2fc15,0xfe6815a3fc15a687b8,0x147b82b498ff056951,0x15a3fc33c15a3dc15a,0xa09c64bf056941ff38,0xcb0c53ec10658499f,0x832c21cef0418a5d82,0x50cb2bc39410659de0,0x658e3fc32c21caf0e,0x2f432c24cbf7191fc1,0x32c314bb0cb093]
set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 233 2573 [0xe69769ac012159b3c3,0x8841478edbc0fb7e75,0x185bde6e765150e31c,0x44e4328ac860e77377,0xa50a2835e628a867f1,0x76cd6cbafd4a2b19c0,0xb228d317f5e6b7ac0e,0x301122d175eb1d33ab,0xa14582b008b36a2ab2,0xa980e23181e82bf145,0x606a8ce628b8172def,0xefa8a6fbe3a732b567,0x5e686afc518051790d,0x3145a2b96694eca2a3,0xe5946053d5cb6728b8,0x11b67117c58b2ebcca,0xb57b8b3726429caa39,0x466330728c828c4009,0x339458146a14684b31,0xa2f059470146e146c,0x902cc518851d0aca39,0x8a051d86976668e51,0xf40728f028ec95df16,0xa01c41c884183bfe28,0x9801ca3c0a3e1ff945,0xf0328f00450974e2c0,0xf2ade18328fc28f8a7,0x20852014eaf28f4474,0x4c18c1140d0c1dd165,0xd4e08a05211376560,0x3aca42]) (by decide+kernel)
def stopd8_62:=stops 40 [0x32fc32c717e3032cbf,0x997cbe044a65f0225,0x94d023bc39410869fe,0x941283bc3941263fc3,0xb70b9045d82c572fc3,0x1eb3bcecc116e76208,0xf59fe10e3d65782087,0x20873fc138d97e0870,0x1cef0410e21a7fe2c8,0x98ff0410ea8ef34082,0xa0ef9c0821cef0410e,0x8c0872fdc6c7f0410e,0x515e6821caf0871c5f,0x875057ce0872bc21d,0xfe5764811fe09724bf,0xd2ff16c117e5760851,0xf661045fd8045d82c5,0x438434ff9008434f]
set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 272 1513 [0xdbd3607a14fd607a06,0x764aeeda9d3b38dbae,0x4315ddb7808805a786,0x58aaf2840a74f0ceca,0x4f0ca1000882efde9d,0x94a11010311c6e5221,0x83786508808184eac5,0x1f10e9e5572e3fc522,0xae52910c7cb2914065,0xc5e6eda5bb6f35b316,0x7329e527d0f72bc8e9,0xf9603982ca460a2e00,0x166284827d42770f0f,0x4fb04ee9ea7284835d,0x17f7a7d7942601a04a,0x86e0f4f0ca1300d035,0xe538be2ca460a3f15f,0xc3462f182281482148,0xeac5d3b7959db3987f,0x70e9d5f8a490a4831,0x17c1ca4629d5cb28f0,0xa2f1983ab9652498f,0xf63ca4b25e3e9ca4a,0x1cd8a69bb0b1bcb293,0x34a7c74fc9a6e9ccae,0xde31bc3472e3045029,0xc52818f293c2938c7c,0xf5dba3b13b317d9c9f,0x3d41d58b07d558b078,0xf2bf8f5db93da527f2,0x805149a93949f73d5a,0xe4ff5f29242914c651,0x94a814a614a414a21b,0xbfb94285df63ca1409,0x15a7eae9e9fc]) (by decide+kernel)
def stopd8_63:=stops 40 [0x488434ff5c08434ff,0x2408434ff6008434ff,0x428434ff0518434ff,0x23f4105e97e082c4bf,0x1808f7180911fa6860,0xe301283fe70c047f92,0x117f218023dc10ca97,0x217045f821812fd2a4,0x8bf0416a5f826918f7,0x1c28f7340871fa1e60,0xe087283fe7021c7f82,0x3fcd020c53ec108197,0xc0bc17c0bc17e6817c,0x45b820ff2fc119697,0x6e08474bf083045bea,0xc115c97fb0116f4011,0xe00851ffc09023f]
set_option maxHeartbeats 0 in
theorem stopl8_63:stopL8 stopd8_63:=stopg8 (stoph 327 2645 [0x750ab4a7eae5f63d3f,0x75b045932969f20756,0x7f5e6b7805835ec1f1,0x5e64677175fe5bb231,0xd5f567f997af57262f,0xb144207219a9f99652,0xdf5fa4afde60374856,0x67bb80dd3de466bd7b,0xc9022f8b270fac5952,0xc611737159cc06e852,0xcfe19db79c4cf0cedb,0xaee98bfaf35bd0c026,0x80890ee2ebdb6a6775,0x34b2262ddab3fcab71,0xef5ec15733dd9f56e,0x4a86e86f4c401d020b,0xef375736bf79e7d5de,0x33b852acbac92e20a5,0xb159c1e5bbe8ddec13,0xdd76d4e9d9ccebb6f0,0x76ebb6f01100b4f0ce,0x4177ef4eac5753a786,0x1b16570206238ddc04,0x6edbc377020613d3ab,0x9420e25a3a7179bb69,0xe6ba0ef7a732b9de11,0xd037c6eca10792c6ea,0xafde9f5ebfd1d3ebc0,0x26a9dbc37a75fe0681,0xf73b31d76e8ab08482,0x84c22286ee3168e356,0xa6bcfda01c076d8ab0,0x791af2b1d5580e001b,0xcc5f67e7f9ac0dd1c0,0xeac583c7775fa8ec4e,0xd41d5839b5e0]) (by decide+kernel)
def stopd8_64:=stops 40 [0x22fc10ac97e78e08bf,0x81263fd8024c7f8d88,0xf821498ff051931fe4,0x2f97ecaa08bf0446e5,0xf042a25f821f52fc16,0x429a5f9db8fe08edcb,0xf022f6f022fc5347f0,0xef141045d820d32f6,0x3a08bf042925f9204a,0x7c7f04e3e5fb8e8fee,0xbf0445e5f8f6822fdc,0x490e5f8cf8fe33e08,0x810a3bf7022fd21c7f,0x7e0886cbf042941df3,0x8df4bf25b1fc112d9,0x1be8fe]
set_option maxHeartbeats 0 in
theorem stopl8_64:stopL8 stopd8_64:=stopg8 (stoph 266 2641 [0x7f1ddd7e93da527f23,0x612cb5672978f03305,0x29b8eb2262dc536853,0x3de57c23e0160d794b,0xf14de1b5f2ebe9ca6f,0x14e25bc0cc5381e3b6,0xee566f5399516f7a73,0xb03de9e18dee893174,0xf7a7314e659594e414,0xa5c0c75689782a53a0,0x19a529d4314da3de9c,0x919421825be894e018,0xc9b62e29d87d1323a,0xc8adef4e671da71561,0x6f7a771a94421a3c52,0x53a85390f622e9dc61,0xd4e6f2dde2652f0f62,0x29dcebd7d38beb86b6,0xdb78a770c0e1d3f583,0xb03dc533c8f95eb89,0xa790a78059317dae18,0x99564531d5625f1614,0x7b3c53d0601607bbc8,0x765b0ad6299dc4198a,0x3d860629a50777154c,0xe074529e003746b865,0x3e85320ea28e2ea253,0x5145cc4a7a0a7935e5,0x8a7e3c76de2994731d,0x4c53f96f21899c4419,0xf13333b3388a3ced0c,0xde226014f3b30bb2b6,0x53cecc]) (by decide+kernel)
def stopd8_65:=stops 40 [0x72f4274117a13a08bf,0x8a9cbf1df045f8215,0xc8cbf7211fdc84117e,0x8bf265045fb918fe09,0x7c0a617c0a617e31e0,0x1b63f820db2fc10c19,0x208bf3071fc118397e,0x2fc10bc97e78117619,0xc124497ee4a3fb9282,0x95897e26a08bf4891f,0xe45b10bf5e1085f861,0x885f8c9c42fc30e217,0x885021f64cf10bf111,0xff611021fe63610bf,0x20a3fe2048c7f92881,0x3186217f10]
set_option maxHeartbeats 0 in
theorem stopl8_65:stopL8 stopd8_65:=stopg8 (stoph 324 2686 [0x62f9181f3fc810c1a5,0xa8ca10e92e6e77822d,0x5b8a802547044daff,0xc6fc69ee67e62ac21e,0xcc6ecdcafafc40a824,0x1b932a0467f6bc6ece,0x2540861bc3d7b2cfaf,0xd2dd7a237f0aaf5f7a,0xbccbfe27b6becdcadb,0xcbfafb356de3b2fd38,0x8dc8cbf4f1e2762dc8,0xb7102dc47209789d9f,0x2d1b7102dca78d1165,0x18b1b51074ece5411e,0x762abca8305f96de69,0x772ed459ed234e5420,0xcc59c3a772b674e562,0x2a14c78be2c1482cae,0x70d989846bf4e2cec5,0x26d3cb4f0ecc71f4e7,0xa7672a08303611c62f,0xc4f5f67de21101e291,0xebe2ce34f122762abd,0x24e9c9c4ecec5c2feb,0xebcc5431ed7f6d9f84,0x5d1d7e56799b6d9449,0x506b032a1c35c54306,0xdf35d378ff9954fc04,0x73714c681b83b9ec0c,0x6e0e8d46956e71b0,0xca890535c5440d604e,0x6e00f9c6ec04e00f9,0x383578138739ae6636,0x3f9fd6a60f67a9aeb7,0xcca8939ebf66681747,0xaa0808357ff9741a78,0xc9a661018695107bfc,0x6e12fe666b9de8ceb,0x1028aecfc6f9141020,0xd71a740dc2d19578f4,2]) (by decide+kernel)
def stopd8_66:=stops 40 [0xb2ff196217f1318cbf,0xff19e217e6363fc431,0xfcd442fe2342fc6442,0xfd8442fe2262fe22a2,0xfe20a2fe2462fc9442,0xce885fc4f85f867c42,0x918f7727085fc4505f,0x210bf22d09f0f722d0,0xc7f22df85bb938ff8d,0x10dbcbf1110c32ff1a,0xdc9061843dca1c217e,0xce0c3087f867861843,0x48ef8da3f86184507f,0x19308a0ef433085fb9,0xde22213e1fe11cacbf,0x2221141df3844421]
set_option maxHeartbeats 0 in
theorem stopl8_66:stopL8 stopd8_66:=stopg8 (stoph 266 2698 [0xdac06e003c004e06b3,0xbb9ec04e14c0dc39d9,0xfb33d76e0edd6cd99,0xd83e7f931a06e0e206,0x270037076ea3dab738,0x6e735c0cdb7392d6b0,0x20370236dce04e1607,0xeccf9e0f0270179703,0x7aa6b9ac09c00dc06,0x6b91ea97d6cce5e3fa,0xd7bce933b7bceb35fe,0xb9c09c1c469879ed1f,0xb0acc0dc11fad7ecbd,0x9015998b8fe95ce9ae,0x3a05c0b79e4e235681,0x9c051720d4bf3cf8b,0x138012e1599f3c0b80,0x3303703bcf271a0fb0,0xe9dbc0458b4d70170,0xaf31aeb1a1c33a6f8b,0x69b58be6f01760a606,0xfb946ad14df02ecb68,0x316461bea2ab817633,0x21d7bb4f7d4dc1f791,0x30320662c95fde07c9,0x7c8940a5c0c581f210,0x7dcf5ca16b062d9cc0,0xa95ece68fd3578b6f4,0xcd75a9815233022cf8,0xc08b0809701b3160d9,12]) (by decide+kernel)
def stopd8_67:=stops 40 [0x222578888c2fdcac7f,0xfd0d4217e222a0af9c,0xfc99c9043fc99d8043,0xfc99c20a3fc99c2463,0xa10bf081625fe37842,0x921810f7343021fa17,0x17e302283fe70c087f,0x348c7b90b842fc6042,0xff082065fe389a2fc2,0x410b70ff085f9a09f0,0x2fc564217e10610b7d,0x2263fd8044c7f8d884,0x841498ff091931fe48,0xa97e108dcbf5e3085f,0x7e3963f8e5842fc20f,0xef042f6f042fc54421,0x482283b]
set_option maxHeartbeats 0 in
theorem stopl8_67:stopL8 stopd8_67:=stopg8 (stoph 253 2718 [0xd14dd6af31b37602a4,0xf7ae022c267bbac1b,0x2c8a78f5db81645bc,0x6bab95ff8e998bece6,0x7a6e375a66d3164cd7,0xb58be6f01760198535,0xa8d3b8a6f8176596e9,0x999fd795702ec67f8,0xba98a47deaf34898b9,0xefef57044892abe2a3,0x2241388598526bbac9,0xcebfcd0e9dbc816730,0xe2b3da9815238c3786,0x4af67347e9abc5b7a3,0xe74df2d5d3188abfcd,0x8579bf4e5e2bffeea,0x2beeaf37fe4a034001,0xdbcaf83c6ebfd33a70,0x662fb3981f4f1ddd7e,0xbab99c3f033057fe3a,0x37cd2d7acd164dda91,0x1fc75ef928d975716e,0x35e2468df7fc546abe,0x9be1a2b7bcd06af37c,0x4ede232a606af24a8e,0xc92a07f0578df7fc35,0xeaf3125466268a667b,0x52bcead37c144360de,0x2424950841ea4a249]) (by decide+kernel)
def stopd8_68:=stops 40 [0x9085fb968fee5a10bf,0xfce54217e3da10bf14,0x7b8217e45e10bf3951,0x41df3820a3bc784217,0xfa318fe8c610bf0829,0x4217a13a10bf21b085,0xf1df085f8d3842ec27,0xa7085fb978fee5e10b,0x2fc63c217e4ca10bf2,0x7d30217e5523f95484,0x64842fc60c217d3021,0xc47f731085f9e085d8,0xbf135085f8bc842fdc,0xc2c4bf2ff1fcbfc2c4,0xfd0dc7f4370b12ff1c,0xc750b12]
set_option maxHeartbeats 0 in
theorem stopl8_68:stopL8 stopd8_68:=stopg8 (stoph 307 1738 [0xd9b9aea76f75abc1c3,0xc840ca190de355e192,0x4c756ab9aab26b0a07,0x355cc36694ede2aa81,0x44806bfcc50c83671e,0xa190c36694ca190de0,0x82aac28683a4c5062c,0x5500cdf2ab00530286,0x3330480286c286c265,0x986cf05d80c80d2870,0xda4186d029dbc761f,0x2f98a1c06d33c68190,0x9b2d42e6e766287806,0xad0d479d98a1e0a911,0x195af1d98aae06d40a,0x6d0099530143818a92,0xca1f0a1f099d943818,0x1b5466ef07e3786759,0x8801bb8d28801bc367,0xd5794481a5108ccd2,0xda8678dac2dc5d8097,0xf00970d288457b33b1,0x8aadbccf578b3b14aa,0x46d903f97c6d719ba9,0x4c876294444beadbc7,0x2f95603304300fd5e5,0x782181d9542144407f,0x28b288c02dce72aac5,0x4016e144603d5e54d0,0xb17cd025c578246154,0xe2bd9d9e512036d1e1,0x94482bca94193af012,0x9e0a9d15e54e0762d3,0xf2ac41b5c6606284ca,0x954815640be51204c3,0xf6d995581357818a1d,0x1b70f1a045836d9e0f,0x2a92c02e029ffb4a37,0x30ff810e3a53333868,0x4ef25fad3ff646b4ab,0x551376976b3fad28b5,0x1b7eda9cb8dc1]) (by decide+kernel)
def stopd8_69:=stops 40 [0xa2fd705897e682c4bf,0xc02c4bf441625f858a,0x85fa00b12fc2c5317f,0xb12fc2c4264bf0b1c,0xc22cc44bf0b1505fce,0x332ff1e47f08bc772f,0x8bc7b2fdccc7f08b7,0x2cbf08bc7f2ff1f47f,0x845aa2fd704597e682,0x317fc022cbf441165f,0x8b505fce08b2fc22d,0x96ecda3fee1ff2047f,0xbd54579a0bd2be405e,0xbd0f92fc2cc2f4bf0,0xd2fc2f7215e802f4af,0x17aa0af9c17a57c20b,0]
set_option maxHeartbeats 0 in
theorem stopl8_69:stopL8 stopd8_69:=stopg8 (stoph 242 1757 [0xbb16e52acc2151da5,0xbccab43d667f586df0,0x5b9b176f328dc03594,0xc168f3f2ad45a05d96,0x2da3b0dc203aded01f,0xa05d9e5b1b88262e5f,0xd8b00fe2d8b17d4e9c,0xc740bb251b8c0aac2a,0xab016efb40870ab73,0x4d16f33b39b8a7fcde,0x579673599ceadb7cc0,0xc280ce035a03386d99,0x671beff379eb8ccd9c,0x84198d6701a807ec66,0xae41b2ae0f0dc81a18,0x56e01e7e3339574432,0x73f2aec35d3431b943,0xd1f372af047c366f7d,0xbd31b3d51e6b39beac,0x5804334abf0abe19ca,0x19becb6166eccf5479,0xdd6aedf9b1952a0bf7,0x3e6561056082e3e55c,0x3d1b838bc9a8d6cbce,0x8f9572b0cbbf3c810c,0xf38f7f9588180b62ef,0xe7acac515c06a05c62,0xa9f0a5b0ac626c56b,0x32b2864ac90ac80ac7,0x1ae]) (by decide+kernel)
def stopd8_70:=stops 40 [0x861ef2100c3dc25c77,0x9030f79030264f7910,0x182065fc818a0f7137,0x6e4c66861ee30314bf,0x93f42ccd0c3f498c61,0x86782f86782fcd0c0f,0x4617f9063f8c32d2f,0xb70b9185f8c0ff2fc4,0x609497e30474bfd430,0x3fc2cc6223f680c2dc,0x1752fdcd4616f08622,0x185725f920b3187b8c,0x2187b84f8c2ff2147f,0xf182b25f9e38c2ff81,0xc4617e79230b7b030b,0xe243131ef0862637c6,0x3059cb]
set_option maxHeartbeats 0 in
theorem stopl8_70:stopL8 stopd8_70:=stopg8 (stoph 263 2763 [0xfd7e14494f29313929,0xc94f6d421510d4fb5b,0x2465ca077f92529c52,0x6c1d4b967c8ca101a8,0xde8ed2b07523172a14,0xb14a5f2af038806634,0xd41dd7707e48ddfe5e,0x8537fb4e141b8aee37,0xbc9d93ac2f8effca75,0xff2e591156dccfad88,0x5e61ab8ffd5e15d36d,0xa923efeeb6ff952d8,0x8c45068e26feabfcaf,0xa2936e17eedc537d95,0x8dfef8d5461996bac0,0x971be898e398473f9b,0x377737de5c6fbb7cff,0x860cb7cff38c52d49d,0xd48086081240c8fe40,0x47a37581ebef710879,0x58352ebe7cd8f55d1,0xd2d9b53007afdff55c,0xaf6ab7e7bffaa5ebff,0xf571dd47bdffda37ff,0x6d7936b2975f3cf9a8,0x3a975e3bba9181adea,0x4447ad907afdee4988,0x276d04]) (by decide+kernel)
def stopd8_71:=stops 40 [0xf185fe438fe3049cbe,0x305dcbf24303e4f732,0x30f7181265fa238fe,0x48061f627e30b713f4,0x7f1828e5f924030e78,0x7e41a3f8c28c2ff224,0x718579188c2dc604a9,0xdc604795e3023cbf4b,0x64f7843141be4a10c3,0xf243141ced87724302,0x37185b8c2292ff22c7,0x60cbe1930be1930bf7,0xbd0c9185f94c8fe30,0xcf0c2fc615597a1923,0x91a3f8c1792fcf0c2e,0x4d4617f]
set_option maxHeartbeats 0 in
theorem stopl8_71:stopL8 stopd8_71:=stopg8 (stoph 310 2755 [0xaf20ae41c407608f5b,0x57885798e14ce47b8,0x19cf7ab95e672579,0xce694d615d013202bd,0x49bfdbf147f80ce14a,0xb937b7fbcb8c2ba826,0x57604ca37f95ea6a08,0xfacaf60c74af406570,0x2658b7a98af535676f,0x23d6c5066f22f2df8a,0x95da15ce0380d415ba,0x86356caf80af719f5b,0x1e0930405c88e6e05c,0xdb91fc80d4196caf91,0x7d005a0603ec151fca,0xadf11eb605a057d85,0x95f27bcafc0af8006a,0x2bf42be8e46e57709f,0xafe11fcea62bf82bd4,0x1052c0003182bfcd4,0x582058185810df98b,0x55b6d7ad42f60ae267,0x88a4d4a953a74ff54d,0xe15f815ec15e015d26,0x7e58385831a960a15f,0x58e78960a0aee099e3,0xbd4c6ada3d6c195fc2,0xa74bb0bca3dc054065,0xf52857804d12da9bd5,0x41615bfbbcdf925a3b,0x292d6a765850584858,0xff94b13bcf16552e5c,0xc2ea2f29232b8455b6,0x5285793689a46b21e6,0x752379979471cd13bf,0x9375179f52a514d0f5,0xbd785e76fa75abb517,0x74b549c341176fa55e,0x5bf478a6019c491cf1,0xb52c2c15e8134c2311,0xd961a1354b92c3049e,0x6cb06356fd1fc961c1,0xd4c4cf9a69777d7]) (by decide+kernel)
def stopd8_72:=stops 40 [0xf1fc854616e2f630bf,0x63fe488fe97230bfc8,0x2c17f92e3fe4a8ff92,0x98df2954c5fe4c8ff2,0xfd014a9779363fc884,0x7b398ff20254bf6711,0xe46e2dcd14779011e5,0xfa03be4e8ff2052839,0xbb1cd0f76771fd9d47,0x1fd52c7f1811cd0f73,0xc4c5317fc04c4bf54d,0xe508ff084c4bbc9f1f,0xb8e2dc713096e6fe3d,0x48d1cd0f7217345790,0x48f1cd0f7]
set_option maxHeartbeats 0 in
theorem stopl8_72:stopL8 stopd8_72:=stopg8 (stoph 113 2823 [0xd6cc2bd826a1a923f5,0xe2f28feb356c5e51f8,0xd4fdcee4eb35fed653,0xf29f4f7161e53fdcc,0xf77ce5ab8f29fddb8b,0x205a0a22a629fb32ee,0x1a529697f89b402943,0xf173b5e55c1a489620,0xee2c48972c44974d14,0xecc2c93e8ae0b20fac,0x62c540658a04cb1311,0xe026d96e4c58a858b0,0xbcaff47ca48ab98c2b,0x4b962e4bf5affe79d,0x163]) (by decide+kernel)
def stopd8_73:=stops 40 [0xf74039a1ee12ed0b7,0x687b8e681327bc21cd,0xfb42fc734507b89b8e,0x2fa1344c6fd8685f84,0xf28c7f127685f0b3b4,0x3da15e12ad0bf4911f,0xe3fe528fe49a2839c2,0x7e6523f85a99497f94,0x8fe16ae725fe5485a9,0xd05a97f95616a5fb9c,0x4bf0b54c5f85aaa2fc,0x50992fc2d7217e802d,0xfc2d5417f382d4bf0b,0xcaf2ff2b47f0cd3932,0xf73b1fc335cecbf0cd,0x2d4bfcb31fc3372c4b,0x337]
set_option maxHeartbeats 0 in
theorem stopl8_73:stopL8 stopd8_73:=stopg8 (stoph 215 2833 [0xe58c858c058b9ca4ce,0x14fddc77fad47b7fb2,0xb1c394658d862c6875,0x8dbc7571102a0731d4,0x3923cde7b49ee8f26,0xc68157f76d226c963a,0x9913956d964b1d19f2,0x14bf71ff67d4b1c16f,0x3e7fd9ec04889f0170,0xaca9df72b4ffd992fd,0xc784fad3fece5caae6,0x102edf5d81225859d2,0x6ebba76eb666ed7604,0x963e7ad76b5d69bdb7,0xd8df0163c358dee3b9,0xbe475d9316ef0ddbed,0xa9daee996403aeede1,0x84b00fe5d8b175f5dd,0x6445ddb51be8025c2c,0xeed7702242c8cf1d71,0x3b39b8a7fcde022c16,0xa05d166555bf2ce6b3,0xbe03f06b7999d019c5,0xbac7fb38b14cce756d,0x3514ff75999b3eff37,0x18e6e0]) (by decide+kernel)
def stopd8_74:=stops 40 [0x62fc335517e68334bf,0x19aa0bf9c19a5f866a,0xc8fe1e61665fe5b8fe,0x7e1e790af401e657e5,0x35057ce0f32be10799,0xdc706297e3840cbf0f,0xfc2ccd0e3f4d0e2613,0x38bf343851ef08d0e3,0xff50e2dc2e4717e1fe,0xc5f8598e147b8ba8e2,0xe36238bfb038bf1591,0xe3f8e1498f7843931b,0xd8e0932fc70bb97eb4,0x51ce8070a3de1201c7,0xf8a38e2ff2ec7f4038,0xb21ce42638b71851c5,0x1c2]
set_option maxHeartbeats 0 in
theorem stopl8_74:stopL8 stopd8_74:=stopg8 (stoph 231 2852 [0x6f73991bced48d75c6,0x37149ef4f66e940670,0x17a93899cb1a59e3bb,0xe171bb18bcbd9b02a4,0x8ba812e19544f45c64,0x908602a47ae022c4f5,0x1809800e200a92d360,0xe04c1f7c761d7e81c4,0xcdcb07caff166c55c6,0xbd7cb7e28a0e58dc5a,0x3e146fc06fb23feb0,0x731288a3fc6fd06fb3,0xc55c81243932d57fbb,0xf7601fcbb5700f3f64,0xa8dfe0164186fe2efc,0x3a0dfc63bb817bd3fd,0xcf3e6353fa78e00100,0x3fbbc7ad3eed5ea5d7,0xd6af16202c0212ebd5,0x20339bfec3fc4de003,0x6a08b93626f85e23fd,0x8409c0428eff337e29,0x1d79eb31d208cb202,0x2290a270977ad85e4c,0xe236e6159f0260fbaf,0xa600f3b714df415004,0xdb98e82a609c637e2e]) (by decide+kernel)
def stopd8_75:=stops 40 [0x11c5b8e0952fc83c7f,0xbc704797e96e38af23,0x2837e10e147b8e08f2,0xd8516e38504c9ef087,0x1ce26e3851efb8716e,0xa50738e14a0f79c385,0x8fe388a4bfcbd1fc70,0xc5f4c1c5f4c1c5f9c0,0x324717a19238bf1831,0x24f2dcf0e2ecf0e2fc,0xe2fc5e4717f97e3f8e,0xff3047f17b1c5f89a8,0xe689f73d1c5ba5c8e2,0x24b0a92f8d16a93e39,0x5c49668ef5c682a4ef,0x171a1033bca2c40cbe]
set_option maxHeartbeats 0 in
theorem stopl8_75:stopL8 stopd8_75:=stopg8 (stoph 262 2843 [0x7427e5980403514fbb,0x3eecb3c0b3b19f5b96,0x9e9fddf3cf9a581725,0x44feecb2c004200b92,0x967c5df203506bb2cf,0xa059f8602d0e45a7dd,0x4406a0a9f765a0005,0x457fa59e003506141d,0x10b380b3f392cd42cf,0x6763a968253f9d4b4,0x36e6fb5f52b89c8185,0x2833518e024a614b42,0x14c04e51bf175dbb7e,0x7145a205a18bcd6a74,0x8e6a2b7e2968c168a1,0x9cc1789684169016,0x3c0a829e5a085bd024,0xb00fe012e09ce00b05,0x935025c2dab93b1c08,0xe06384e826fd614b2,0x28ec704010c04ea353,0x69c964e1dd852d0c5e,0x1d9694021816926a59,0x500b765a21c96b4bc5,0x16440baf209185a516,0x2e09d6169609d01654,0x4b8595725a6059d01,0xe0e0a169c169a0ba8a,0xcac2ca4f0bc96a0169,0x59d6d1c181c0c2cb82,0x2968a53c503142c69c,0x9d8165e725a885918,0xc96a62ef5a96a4018a,0x2a409da6a614b4629f,0xeb772d1cd75dbd7930,0xdf5bda7dd969053cda,0xf4b54319aec5e45a7d,0x502d5cfb7a5ab05aa8,0x560b59252d602d542d,0xb5a119be5eba2e8b]) (by decide+kernel)
def stopd8_76:=stops 40 [0x516779a34b2ed5447f,0x6824cbd341265fae34,0x92686297eb8d0659de,0x297f9863fae3418a77,0x8a98bfe018a5f862e6,0x5fa00c52ee90629761,0x20093e7fe689f0c5f8,0xc68b0cef2632c32dcd,0xd6e2f4d6e2ff31c7f5,0xde58a4c25b9bf9a2ec,0xb616f40d16eb8d1629,0x7a688a4bf846911de6,0x5e64f9a1752bcd1149,0xb8d1deb8d1799de49a,0x9a2fc9342ccd1be49a,0xe26a68bd135345fb40,0x2f72f527c6c4d15]
set_option maxHeartbeats 0 in
theorem stopl8_76:stopL8 stopd8_76:=stopg8 (stoph 108 772 [0x639f5f72e32d6c7ae2,0x8a8a8b5d0b5c3696b,0xb000cb5f0b5e29f929,0x183655316c203579a5,0xeb3cb6219fd6ccb600,0x210ef8b88a8ccf366d,0x3d2d8cc62e22a7bd65,0x616cc7352516ca16c8,0x3e45b4b96ce16c816c,0x43c75250a5b29c8bce,0x5b480eec7ce3716d0,0xa1f0f67c7145b585b5,0x32db82db42db0eb9e6,0xb6019fd66c3c196de6,0x6c31f5f265679a541c,11]) (by decide+kernel)
def stopd8_77:=stops 40 [0x5c68bdcef5c68bd4ef,0x5d48d1de906f3490af,0x7ae3413277ae8468ef,0x1fd71af877ae1af347,0xbf60d17e13e68bfcc9,0x9397c6859cbe846931,0x8fee7e3fb9f9a2fcd0,0x2f4d05697f99a3fe65,0xc89c7f227345f8789a,0xc4d16e68254bf1dd1f,0xbd3411e579a1a52dc8,0x5e94a3fe678fe1c668,0xff3447f7411fcd0b49,0x55cbd09d345e84e9a2,0x4d17f9aa3fe698fe68,0x99]
set_option maxHeartbeats 0 in
theorem stopl8_77:stopL8 stopd8_77:=stopg8 (stoph 152 2928 [0xa28e3074a538e49469,0xe30dc7971d8a08a18,0x321b0e049449c4cc4,0x9e5207184e4a7ac1ba,0x950ed60eb20e0e1252,0x252f0d429541d5815e,0xe34f2a1483edc3409,0xc59e8ddb681c6a1eb6,0xc81c3cdeb67bde7ad7,0x9ee9b03b07acf87bba,0xa23cf2cf7381a32ba9,0xd681c310767c3c1e1e,0xad4299b8a0f8c02a22,0xf81727d46d7c8a6c3f,0x98b3e1fdff90108069,0xd7dfc1ba1ea628127a,0x3cade3579e55743d9f,0x39efef5ef]) (by decide+kernel)
def stopd8_78:=stops 40 [0x9b23fe6b8fe43268bf,0x45eba19a2f4d1e897f,0x2fa9782fd0b47f4ad3,0x336cbef085a5f7829f,0x5f78cdf2fbc66e97de,0x67297de338cbece1f0,0x5f784c5f059f82fbc,0xbef01325f42f05f52f,0x919697de3e17c35fe0,0xf3a47f5d60bfce71fe,0x22ed7424c6f880a62f,0xe758fe20253e5f880d,0x2fe10809762039da5f,0x823caf5c34a5bae095,0xb495f9de3fb428feb,23]
set_option maxHeartbeats 0 in
theorem stopl8_78:stopL8 stopd8_78:=stopg8 (stoph 153 591 [0x9d7987b3e1ecf96e67,0x10f63bf0ae3d1599e7,0xf7bb6f2e54179ba310,0x2b948771eade762ed1,0xb0e6427f6c6ff7b7ed,0x2e581e24743b38f401,0x72eff7a6a8b0c79e39,0x38f42f9730172e3890,0xc97e1b4afbfadb6e5d,0xb9d8be2e68717323b6,0x1738725cd05cd8edb1,0x54b991e8a5cf1c973a,0x7b8ba031fe2e7c353f,0x73413cba11c5d018fc,0x1ddd779de265d089f9,0xb1a732b46b33fb9744,0x6cba30ba11db7eb7d9,0x7385dcb9b09e5c792f,0x2b944cba309e5c80c9,0x72233b6c973a6d971e,0x192e78b1]) (by decide+kernel)
def stopd8_79:=stops 40 [0xfd54c7fcf31ff3c47f,0xa8fe1726265fd20ff2,0x5c86597e1739ee5fe7,0x97617298bfe01725f8,0xfa86bcb77451fe105c,0xcf92df53a296fabe16,0x8b7d41665beadc5bea,0x6fa83e4b7d498b7e1a,0xacfb2df504c96faa11,0xdc20c2ccb7d59fa5be,0x3e4b70834c5bf00832,0x61325b841c22dc20c,0x7c244a8efa48951de1,0x78d7a25477a2541327,0x545f8baaa2bd12af87,0x362a8afb0a8bf09f]
set_option maxHeartbeats 0 in
theorem stopl8_79:stopL8 stopd8_79:=stopg8 (stoph 133 809 [0x6d8f5e1669a2b3bad9,0xdb7d8db1e8d66637ba,0x833d99bf785695e694,0x39b65d300cba509974,0x4ba839da6b725d305d,0x540bb47a1392ea4571,0xe5d59cfddb8a6fb297,0x75c2b9a5d685d60aea,0xc17622bab9760175e1,0xea0e4bb3392ec83175,0x2ed42ed0b06ac1adb2,0xee0db2edc2ed8b068d,0x2ed82ee4b06b6ec1a2,0x9fc32e242ee8afeb9,0xf4e519778725dd85c5,0x8d319718759716632e,0xfbb3c9a3e4bab36cb,0xa5df05da05d61b72e9,0x4d54bb50bad0ba5099,0x2efce]) (by decide+kernel)
def stopd8_80:=stops 40 [0x8be167545f425498df,0x7095545fa4a8fe24ea,0xff1fc23d515e34aa8b,0x825be808fe2d2a8afc,0xe808e96fb0d04b7a06,0x9496fa063fec11d2d,0xe4222525fec1292de8,0x5317e253a0e5fe828f,0x7129f85fa01292ec4a,0x25d96e42340b7a1b0b,0xe5ba258ff421223de8,0xf4112cb7a1f0b7a035,0x4c5bd00b32de82d596,0x325bd0845bd0405bd0,0xe868596f43424b7a01,0x9bd02d]
set_option maxHeartbeats 0 in
theorem stopl8_80:stopL8 stopd8_80:=stopg8 (stoph 120 3007 [0x23136824a26a24d30f,0x542edb80908bb6dd21,0xc26624e587b2cf3300,0xb6a187edf34824c387,0xdcf3351679eb7407c3,0xf473a6d99b73d74db9,0x605d1665531399e301,0x90e9b216f403ec7bda,0x2eeb77207a10fadc03,0xb4d6e493f2080fa139,0x478c1c2791f5d9f973,0x30849c4e2709e67d2e,0x2e4b92]) (by decide+kernel)
def stopd8_81:=stops 40 [0xf616e423b0b7a0a0b7,0xc2cf616f0b6223dd2e,0xe16c2dd06c2df6262d,0xa0b7137d85bec0992d,0x56a88bf2118488dfd8,0x347f848931bf61117e,0xbd441265f856a22ff4,0x12d1fc4b5117e8824c,0x52dc8c5116e88254bf,0xddc88bf4411e57a21a,0xa21692bf43c7fdc88b,0xea22f4275117fa223f,0x22fc995117fa263f84,0xfcf45117fa2a3f90ca,0xa88bf444525ea22292,38]
set_option maxHeartbeats 0 in
theorem stopl8_81:stopL8 stopd8_81:=stopg8 (stoph 182 3025 [0x900fa00e03a6d2e9b,0xd4086007d1bf4ff3f2,0x3e98c9c974dbb901c0,0x167dac07009c403500,0x3807000c626f1937e6,0xfa096893e6c808b319,0xcbad3f90958988e3d3,0x3d64626238f7b8fcf,0x1211c7cdabe4deb4fe,0x69e1cdb39a6ddca7ee,0x9f927e4fe7190958b0,0x18f48b5a7e7bd63c9f,0x27913f9a4c53714b1a,0xfb8f4fc9fcade58b8f,0x8463c9e0f4102e42b1,0xc3fd471e4f4e7e5c80,0xd0978913d4445f5127,0xb27c3179e5e8a60528,0x60d8ddc9e8913cd8fe,0xf3f7a37367fcf2f408,0xe71fa9b1eee49f0d9,0x8b303a1033]) (by decide+kernel)
def stopd8_82:=stops 40 [0xa2bc90ba95e26a88bd,0xc180599be25e2f8ba8,0xc02ce31bfc090599bf,0xc5fb3c8ffc02cc51bf,0x986997a16778bd0b3b,0x3f8598f697fa2e3f85,0xd22b92fc2cf717fa32,0x697fc0adcbfe058e5f,0xffc024cbfd1b1ff805,0xfc27d0177a3a3fa4e8,0xfa4d97fa3e3ff01852,0x5fa328fe13e8ca5f84,0x25fb4784f97e13ed1a,0x3a5f84f98f97e13ed2,0xd265fa4c84f97e13e9,0xe7823f84f9e097e13e,0x1804f97]
set_option maxHeartbeats 0 in
theorem stopl8_82:stopL8 stopd8_82:=stopg8 (stoph 161 2792 [0x1364b320be9192fa02,0xdc17da17d817d617d4,0xfc8717e217e017de17,0x32fc82fd42fd02fcc2,0x8432fdc2fd8f797e64,0xd34b2ba8317ea2b97e,0xfc062fd82fa0e551bd,0x19a58aacd810c7ddc5,0xed6597d233e299567f,0x1b3c3468f465fc8cdd,0x8cbfa3ac9b9ebd733d,0xb8cbfc352fec46cf06,0x13c3551bd2ff4dbeb2,0x1742be293da1fc15eb,0xcbfe31ea8d5fbaf618,0xb52ffcd51ea5ff10fa,0xdaacbfd29e07998d5f,0x17acbff3586cfdfa,0x486a9804180275a330,0x300cc68c997f463300,0xcc0526d5bd30143010,0x4d5d61977c63]) (by decide+kernel)
def stopd8_83:=stops 40 [0xa2fc27e317e4827cbf,0xfe02825ff0bc5f84f8,0xbfe1b8bfd211fda2c7,0xffa4a3fe918ffc0784,0xfe90ac97fa523fe938,0xe5c7fb072e5fd831d2,0xcbf49fb05fd86952fc,0x84a12fec19097f61a5,0x992fd28ec17e9423fd,0x2ecefc7fb077e5fd86,0x2fd8582fec202eec52,0x1fec0a2fec462fc958,0x89fd2f1ff4b47fd2b,0xe531bec03e531be363,0x1f31931be483]
set_option maxHeartbeats 0 in
theorem stopl8_83:stopL8 stopd8_83:=stopg8 (stoph 194 2795 [0x66038acc0636e0e5ef,0x5583ba6c9c3266041d,0xd8068f18a6000ae371,0x73e9819810180c332f,0x585062b3068cc060bf,0x1ddd5eea83d3ff7b5b,0x9be7a6049b55fb2b4f,0xdf86ac0f559ddd5eea,0xf9e96666d3457be7d8,0x2837acc0a31ebb7a7,0x1e7bea4d3f54c0b353,0x911e07998cdf6a606,0x6069d66061f056d34c,0x100c0f3acc0e2ee3fc,0x98201aa982273363cc,0x67bef8c9a7e4cc1231,0x5cf8cf304c9b35e982,0x5dbf59330543050d7c,0x1215eb2660b0f4c0b1,0x344fcd2266b526a8c,0xc9d660c06982e7853,0xff5266bad3f0214266,0x81314f7306827e14d4,0x7a5f905df84fb75966,0x432fd0306cf797e643]) (by decide+kernel)
def stopd8_84:=stops 40 [0x7e58e98bf0f91498df,0x15a98bfd311fcadd31,0x98db0934c5fe998fe,0x37c615317fa6a3fc24,0xc98df250931bec2126,0xbf2891fe10a4c6fc28,0xfe9b8fe28298bfbc98,0x8785317fb9317e9163,0x18be242ce5f301672f,0x301272f859c517c2cf,0x517c24f18be2424e5f,0x32f14579232f2bc49c,0x1f25ede0f92fda6c7f,0x7f1ed0f92ff4e47fbc,0xfed3a3fee0f92ff4ec,0x69e8]
set_option maxHeartbeats 0 in
theorem stopl8_84:stopL8 stopd8_84:=stopg8 (stoph 128 3061 [0x3d5966e30503070572,0x1bd479a66764c150ef,0x6f3364f1b260b12b3f,0xf5ef30740214d65d9e,0x1f3acc1e197ba7e6a0,0xd3fd65e6c983a7e4cc,0x352a14c4d6330295c1,0x82e32698c1d0c170c8,0x75307cdbb22e598321,0xd02b229a653e987a1,0x10082532aaff16e966,0x1d85dcc2115c1111c6,0x83b6dc6118611081d0,0x9c815184a2b81d8184,0x6110610060d9ef32bb,0x420bd66121b661180e,0x2a0e61306b2b984a18,0x1373]) (by decide+kernel)
def stopd8_85:=stops 40 [0xff50c7fd411ff4fc7f,0x4afd491ff51c7fd451,0xa94c2fc515415f3851,0x1925fd21832fa94c2f,0x97e7a917748aacbfa4,0x78ffa9a11a5fea5846,0x3f97784697faa23fea,0xbf107505fea98fe5de,0x4bf5ad0ad2fcc24234,0xb5d1cbf3091fc2b4c2,0x2ff5542b4bf7471fc2,0x579858ffaae3f856a8,0xa01ab2ff5647f3cb50,0xe96e32280b7402165f,0x9214a5f09ea027d00a,14]
set_option maxHeartbeats 0 in
theorem stopl8_85:stopL8 stopd8_85:=stopg8 (stoph 127 3111 [0xf199ecb616c63b63ae,0xbea762f8eadb7994bd,0x1e45f0be17c288791,0x448ef33938e9accece,0xdb4ce0448efbb59ec0,0x9ec4b67a6ceedb77d6,0xce04d12ad0268323b0,0x86b1df689ee33d91f2,0x21c17b4fa77dace043,0xb3f204388cefb65670,0xf24b69766746f5dccd,0x1f9363fbc9be8afe09,0xd18d38c032cb18ffe4,0x1297a27]) (by decide+kernel)
def stopd8_86:=stops 40 [0xf0a50932fc3c4294bf,0x772f906ad97e81a7cb,0x7921772bf5747f2511,0x897e8357cbf177145,0x4424cbf0f12512fd02,0x3c432cbd0f10cb2fc9,0x4be402565f2012b2fc,0x97e2563f0958fe8358,0x24cbd3d30932fd018a,0x424cbfd630932fcf4c,0x96ee5280b73151fcc5,0xd2cbf13f3432dd0351,0xc7fd671fd06b297e81,0xf41ad25f89ffc2ddd2,0x392dd00f097680c2cb,0x5acbe4059228e72c93,0x106b697c83]
set_option maxHeartbeats 0 in
theorem stopl8_86:stopL8 stopd8_86:=stopg8 (stoph 120 3114 [0x22c27d86168461884e,0xc013f030b82963fcc3,0xda938a9b3185e37f30,0xdd661992cc33318ff3,0xd013f430c8e228c331,0x6e186c186a2330c430,0x405fb0fff18685a998,0x16c0440e7186a0dcc3,0x87ba0ec0881df77ab7,0xeec0440e1bbaedadb6,0x3777dcc3a0c390c380,0x547630dc30ec30d8a6,0x17b8fbbd140c02ffda,0xb1c37467ad1de50300,0x5ed358c3fcc3c3acc3,0xdf7936dfef26fb2da,0x1bfbd30f430f0e4c3d]) (by decide+kernel)
def stopd8_87:=stops 40 [0x36d06b797e81a94bf,0x240758bda02edd3612,0x9f0901b70900a3ac94,0x7e8038cbf848141b61,0x1572fd004e97e8371,0xa7405deb98ffae23fa,0x3280bbd771ff5d47f1,0x1c9fd791fc63d015e4,0xe28af147d7d27f5ec5,0xc7f347f85fa6a8fe28,0x30bf0bfd811852ff5f,0x84fe16fb0a3fec18fe,0xc48fe31f90afd871fc,0x17e48cf4bf6067a5fe,0xa51a5f99e8a2fccf63,0x35384a97e12]
set_option maxHeartbeats 0 in
theorem stopl8_87:stopL8 stopd8_87:=stopg8 (stoph 90 3134 [0xad49a26016fef5e93d,0x293e4a7fe341a80853,0xac939ef2600810c18c,0x7fd95b4bf7ff7feff7,0x81a3b1bece41e85002,0xf0eeeefbb737d96c2d,0x1edb3e42fbd9042c5f,0xe405c86ca2ab8bcfba,0x2140b90be9ab609300,0x5dcbbb81721065923]) (by decide+kernel)
def stopd8_88:=stops 40 [0xf3330952fc255aa4bf,0xbf6ab0952fc254774b,0xc7f1bf0952fc25504c,0xf2412a5fb00952fc6f,0xbd1fc254517e12b18b,0x2316af2dc8c4ef4b73,0x11e57b008f2bcf0c7f,0xbc23c515e11f18af24,0x2bdac423caf08f1dd2,0xb2bcf0c23caf08f493,0x7f2bd9ec23caf08fd8,0x15e2ff63423caf08f6,0xa09766c23fc20d32fe,0xe13a797e4a12833e10,0x165977b1e3fc21ed2f,0x63fc2dc5fc20e32fe1,0x8429419ed6]
set_option maxHeartbeats 0 in
theorem stopl8_88:stopL8 stopd8_88:=stopg8 (stoph 195 3142 [0x9f76409304d6e502e4,0x1b2a65dda4032c0b92,0xc80420c3cfa3278172,0x66c3c9996593c032f6,0xb0e3c9e52a59f04982,0xe94817213c02b796e1,0x178205c977e6624a89,0x930cf9324fd5da24cb,0x58a405c92d3fdb9640,0xa32da3942f865a7ff6,0xaef9009196f946e91b,0xdd22cf336df201009,0xb205a09582814a00b4,0x8c6964b6c0258d1fa4,0xc8294276c0244f052,0x38168253494ad5405a,0x493ff0f3dfcca96890,0xadd4cb8bc7c3ce7e65,0x27e4d6da34c8948cd8,0x4039720351d6a80d41,0x24fd59b64c0351c80d,0x532acf8a40e4622995,0x25f401264523167c]) (by decide+kernel)
def stopd8_89:=stops 40 [0x527c77e113f082749f,0x4c264bfbc1325fc213,0xfb8264bf0e30992fc3,0x3feca8ffb263fec88f,0xd8fe8ce3fecc8ffb2e,0xb663fecf8ffb3a3fec,0x65fa26de2fef1b997e,0xfde6b52fca6c7fbc53,0xe8ff78874bfbc76e5,0x97e92f78bfbcd6e5f9,0xe6ba3fde6bb2fef35c,0x85ecaf242f257ed08f,0xed18feb6a3faf68fe4,0xfecd23fed38ffb4a3f,0x6d48]
set_option maxHeartbeats 0 in
theorem stopl8_89:stopL8 stopd8_89:=stopg8 (stoph 169 3135 [0x1600318db267cc8f5b,0x8e185bd0ec1fb3ace0,0x8406388eb32aba146f,0xd81fa58c72118a6ca2,0xde6476142431c8941f,0xc732c8c51c3837cab4,0x996a378242786c50a0,0x5ef3edd048431d037d,0x69d5a8cde090928df8,0x97745d40c750df7697,0xc39d46074e636531cc,0xa870f05833c0cc68e1,0x5ee751ade72695e673,0xb9f461c40f0daa6bdd,0x8cc7601c6f5e3c8357,0xc198ee1a68f131d806,0xf60a2863c16718ee0d,0x3ab6d7afb1d7077dbb,0xddca8b7bd399d6f6d,0x347130c7909a7149cd,0x14af9bb1bdd36e142c,0x1b9]) (by decide+kernel)
def stopd8_90:=stops 40 [0xd145fa3d8a2ff6ac7f,0x228bfdb11ff6bc7fda,0xf9048fe1c62941de41,0x3505f89b87197fb663,0xfdc2941de3ae28bf0e,0xd71ff70eb97fb6bb8b,0xdc5f9918ffb8c8cbf1,0xc4df717fbb6e4bfdb7,0xa2bdd4452833f7282f,0xa2acf0a2be60a2ba60,0xf17b14578bc8a2bcf0,0x2bcf147fdbd1ff6ec7,0xf2bdaf45a4af1694a5,0x8d2fcf145a4af1696b,0x3831fc274e0cbf09d3,0x27496cbf]
set_option maxHeartbeats 0 in
theorem stopl8_90:stopL8 stopd8_90:=stopg8 (stoph 212 2143 [0xd8eda63d06b0a42cb6,0x31f0b3b51496ab8a63,0xb5046102a054efaf45,0x72a2dee299d6f1d5a4,0xb4b17eeadf8ba9d0a6,0x4786d4aa462a9752a3,0x4e15f5e8a63e86b175,0x2eb69d46b7146fc805,0x5bc61549af0d8314d5,0xf61948af0daa6bdc53,0x4506283463706d6294,0x6eb51a9fe2b7e29b91,0xc7f0c7e392d0c26b4b,0x55853e04d693fcc800,0xa155814fa1d265a205,0xf3204b6ab50a27c968,0x168c19061904135c4f,0x326db31690168e1908,0x990c6d990a190a17ce,0x6d990e190e67e5e48c,0x5af56579d4d9799750,0x959419dee829e003a1,0x9e1bd3295b23e7551e,0x8815b2a556877ba0ac,0x3bdd9415906fd756cc,0xc0f9fe40860c6cab55,0x155c4dceca7f0]) (by decide+kernel)
def stopd8_91:=stops 40 [0x4bf21f1fc27487cbf,0xd4c7f09d7532fc275d,0xfdc31ff7047fdbf1fd,0x1ff7247fdc71ff7147,0x3c7fdcd1fd9ac7fdcb,0xdd31ff7447f44f1ff7,0xff7647fdd71ff7547f,0xddb1fdd547f3d17552,0x12fa618697d3068cbe,0x2468cbf99bba5f4c0a,0x2fccc47f0c93312fc3,0x71fc32479cbf0c90db,0xc93352fc32777cbf1e,0x8284bfde31ff7847f0,0x1dc8fe7]
set_option maxHeartbeats 0 in
theorem stopl8_91:stopL8 stopd8_91:=stopg8 (stoph 272 1818 [0xecc53f84c8578198d2,0x91e7653f86b78a800,0x218e71f2b6a9d98a7e,0xaedd991259cf5dcbd0,0xee5d4f3b33b5fb796b,0x58c54081fdaeeabaee,0x46a581aa5a3eccf773,0xaf2e879a6322887776,0xbf62991658cb78f773,0x926d2c202ffc03e0ca,0x230b18fc7d97eafd96,0x1b4b090bff32a9bc53,0x8fe1bcbfdbe54de086,0x3323c17932383234b1,0xda585055812faa5556,0x51da0e6c64016f2d28,0xdda1eafd8a6ca77e65,0xc51c8894b4d0c9036f,0x3799226df17ead919b,0x652ffc299242b62d38,0xe29b297fe54de5a59b,0x498765418cf0652714,0xd5e29a39105a794e6,0x940ed9e54183919e66,0x14a8319f6f16a02bcc,0x5410cf1c90661fabcd,0xac7393655796981d9a,0x2c1bc992a0bcc3d5d4,0xce649864886481a99,0x6f9ca8a64b9677264a,0x8aed7e9e19dbade2ff,0xd064c864c1e763e9d5,0xfea99363ad2faaf664,0x2ac46]) (by decide+kernel)
def stopd8_92:=stops 23 [0x1ee5f9228fe7836cbf,0xecf1dc97678284bb3c,0x914bb1a13c5d9e0db2,0xd9ede52ecf07b97678,0xfde91ff79c7f3c5025,0x1ff7ac7f7571f9d5c7,0xc47fdef1fd1a47fded,0xdf71ff7d47fdf31ff7]
set_option maxHeartbeats 0 in
theorem stopl8_92:stopL8 stopd8_92:=stopg8 (stoph 182 2738 [0x4fe2969eccfc7abdde,0x3274147cf63d9e64e1,0x53280327c16403278,0xf3290328c3288e4ca1,0xc5211bfaa339865296,0x29c3298f20756f3b17,0x54c8125f2d482c2c3,0x47cf195437f32a432a,0x5602fa055afb332ac1,0x132b8a732b43b155e6,0xc3432b032bc17f5fc7,0x190433f5fa72d4c3b2,0x60194c015e018a0a44,0xd5e65780858a996219,0xc9004a029194e65904,0xcb405903c659809302,0xcb63932d4169ccac0,0xf94899722bccb80cb7,0x1a32a8329c6606281,0xf3b2c3832cc17ccac1,0x6fa9d8be320cc787ea,0xbc0cbb0cba1530a0e4,0x68a4801e613e4cbd0c,0xd96c2d8c8435145933,0x655d6bbd9d77b3b537,0xbb6b23c65783fb7aef,0x7c9a5b6b667dded2fa,0x14cb]) (by decide+kernel)
def stop_d_8:=((((((stopd8_0 ++ stopd8_1) ++ (stopd8_2 ++ (stopd8_3 ++ stopd8_4))) ++ ((stopd8_5 ++ (stopd8_6 ++ stopd8_7)) ++ (stopd8_8 ++ (stopd8_9 ++ stopd8_10)))) ++ (((stopd8_11 ++ (stopd8_12 ++ stopd8_13)) ++ (stopd8_14 ++ (stopd8_15 ++ stopd8_16))) ++ ((stopd8_17 ++ (stopd8_18 ++ stopd8_19)) ++ (stopd8_20 ++ (stopd8_21 ++ stopd8_22))))) ++ ((((stopd8_23 ++ stopd8_24) ++ (stopd8_25 ++ (stopd8_26 ++ stopd8_27))) ++ ((stopd8_28 ++ (stopd8_29 ++ stopd8_30)) ++ (stopd8_31 ++ (stopd8_32 ++ stopd8_33)))) ++ (((stopd8_34 ++ (stopd8_35 ++ stopd8_36)) ++ (stopd8_37 ++ (stopd8_38 ++ stopd8_39))) ++ ((stopd8_40 ++ (stopd8_41 ++ stopd8_42)) ++ (stopd8_43 ++ (stopd8_44 ++ stopd8_45)))))) ++ (((((stopd8_46 ++ stopd8_47) ++ (stopd8_48 ++ (stopd8_49 ++ stopd8_50))) ++ ((stopd8_51 ++ (stopd8_52 ++ stopd8_53)) ++ (stopd8_54 ++ (stopd8_55 ++ stopd8_56)))) ++ (((stopd8_57 ++ (stopd8_58 ++ stopd8_59)) ++ (stopd8_60 ++ (stopd8_61 ++ stopd8_62))) ++ ((stopd8_63 ++ (stopd8_64 ++ stopd8_65)) ++ (stopd8_66 ++ (stopd8_67 ++ stopd8_68))))) ++ ((((stopd8_69 ++ (stopd8_70 ++ stopd8_71)) ++ (stopd8_72 ++ (stopd8_73 ++ stopd8_74))) ++ ((stopd8_75 ++ (stopd8_76 ++ stopd8_77)) ++ (stopd8_78 ++ (stopd8_79 ++ stopd8_80)))) ++ (((stopd8_81 ++ (stopd8_82 ++ stopd8_83)) ++ (stopd8_84 ++ (stopd8_85 ++ stopd8_86))) ++ ((stopd8_87 ++ (stopd8_88 ++ stopd8_89)) ++ (stopd8_90 ++ (stopd8_91 ++ stopd8_92)))))))
theorem stop_l_8:stopL8 stop_d_8:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_0 stopl8_1) (LevelN_append stopl8_2 (LevelN_append stopl8_3 stopl8_4))) (LevelN_append (LevelN_append stopl8_5 (LevelN_append stopl8_6 stopl8_7)) (LevelN_append stopl8_8 (LevelN_append stopl8_9 stopl8_10)))) (LevelN_append (LevelN_append (LevelN_append stopl8_11 (LevelN_append stopl8_12 stopl8_13)) (LevelN_append stopl8_14 (LevelN_append stopl8_15 stopl8_16))) (LevelN_append (LevelN_append stopl8_17 (LevelN_append stopl8_18 stopl8_19)) (LevelN_append stopl8_20 (LevelN_append stopl8_21 stopl8_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_23 stopl8_24) (LevelN_append stopl8_25 (LevelN_append stopl8_26 stopl8_27))) (LevelN_append (LevelN_append stopl8_28 (LevelN_append stopl8_29 stopl8_30)) (LevelN_append stopl8_31 (LevelN_append stopl8_32 stopl8_33)))) (LevelN_append (LevelN_append (LevelN_append stopl8_34 (LevelN_append stopl8_35 stopl8_36)) (LevelN_append stopl8_37 (LevelN_append stopl8_38 stopl8_39))) (LevelN_append (LevelN_append stopl8_40 (LevelN_append stopl8_41 stopl8_42)) (LevelN_append stopl8_43 (LevelN_append stopl8_44 stopl8_45)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_46 stopl8_47) (LevelN_append stopl8_48 (LevelN_append stopl8_49 stopl8_50))) (LevelN_append (LevelN_append stopl8_51 (LevelN_append stopl8_52 stopl8_53)) (LevelN_append stopl8_54 (LevelN_append stopl8_55 stopl8_56)))) (LevelN_append (LevelN_append (LevelN_append stopl8_57 (LevelN_append stopl8_58 stopl8_59)) (LevelN_append stopl8_60 (LevelN_append stopl8_61 stopl8_62))) (LevelN_append (LevelN_append stopl8_63 (LevelN_append stopl8_64 stopl8_65)) (LevelN_append stopl8_66 (LevelN_append stopl8_67 stopl8_68))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_69 (LevelN_append stopl8_70 stopl8_71)) (LevelN_append stopl8_72 (LevelN_append stopl8_73 stopl8_74))) (LevelN_append (LevelN_append stopl8_75 (LevelN_append stopl8_76 stopl8_77)) (LevelN_append stopl8_78 (LevelN_append stopl8_79 stopl8_80)))) (LevelN_append (LevelN_append (LevelN_append stopl8_81 (LevelN_append stopl8_82 stopl8_83)) (LevelN_append stopl8_84 (LevelN_append stopl8_85 stopl8_86))) (LevelN_append (LevelN_append stopl8_87 (LevelN_append stopl8_88 stopl8_89)) (LevelN_append stopl8_90 (LevelN_append stopl8_91 stopl8_92)))))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:3703=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 354 354 3703 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=3703) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0x7e407f0040be0040bf,0x61fc0162fca0fe00a1,0x8fe12200bf002125f9,0x2fc7047f003825f848,0x7e1523f800a92fc03e,0xac5f801c32fc29c01,0x25397e45600bfac3f8,0x2f83002fff002f80,0xbb2ff1002fc0402f83,0x25f88005f08005f800,0xbe7400be00b0be0011,0xbf0010bf0400bf00e0,0xbf00d0bf9000bf1800,0x3400bf0038]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1244 354 [0x4efa64bec5d2765599,0x7329497fe73246f0fa,0x94a5294a4f8ab1e349,0xbd9237f333bd971252,0x90b9253697b246f0fb,0x9493a52997a3b2a97d,0x4977959294a41d2996,0x3c925264f331197a83,0x294a5294a65e95489d,0xc9268bfb9dc5697925,0xcbedcf863622af3cbe,0x3d34f9e94a5294bc8,0x4a41a526a52997e789,0x931732bd1e797b8929,0xf5cf2f254b9e49e492,0x5294a529483c929491,0x552fb17297924d624a,0xb7a90a42f322ceb766,0xd15d564f81d22e6a52,0xa6908bd48d5892545b,0x90d9252ca4afab17dd,0x1b652beed3bb99248b,0xd5592fb24d8eadcd12,0x7973246daca4c64d16,0x84a5e49b0baac9b6ff,0x5cdb62370d532a97db,0xe77da2e6a53f4efb48,0x79344356655e5265a0,0xc6a65d6bb37845f6ff,0x2aec3e68559954bec9,0x54c045fa47ac5c8a2d,0x56892949ad45a95da4,0x24dbec9294a5291727,0x4ad35add925485d32f,0xb9a94c3dea7ed0c4ee,0xc6a24a66e9ad07fb23,0x992179638795879918,0xab4df1fd973e96b24d,0xa2aa9d8a3aeae9bd07,0x978958fdb68ed14a9,0x82892ca5284515ddb8,0x5b4aeedb992fb2da97,0xd29b2ac97d8b97dbcb,0xf42fdd655fb21724cb,0x1cb69a49db2fb17697,0x4bcd2a275992717df8,0x93d5957a4fb6b890b9,0x9463d1914d685d2654,0xf21fb6b1ab1ad13b90,0x4b59260294a5144f49,0x4bec89ee5af4bed277,0xab8d0c62c79918baa6,0xf2fb24a5ea52a15488,0xe0aa7cf49299502ac4,0x3495029565eee8edd4,0xed979535597a5b41c7,0xec5d3cf2b33f64c90b,0x6b2abdd769d35cf54b,0x9e8a4c292cedf3d2da,0xc7d4487a28a8aaa3ae,0x4a5294b93457c63c6d,0xd1399b7dbe6ad3ad2f,0x43699797d8b928d4a3,0xb3a3f29975a5eb52d6,0x2a22de36237e245d18,0xa65f30d125294b927a,0x14bdc4c925294a5294,0x8ca2aa8b8a31a546dd,0x4a63c6b47047bc7f44,0xa908a319b56174a529,0x94bceea3be89cced33,0x733599da77171bf17d,0xd97db252f3368cea27,0x171bf3277dbccc86d0,0xfd0ca763fc8d99da77,0x514f45451399b11c78,0x3748ee4d7e2645d34d,0xd2bf4cbb1c8fab256b,0xf661d1d7489d26b550,0xc52e4d78ee8ef89215,0x494a534d52529a969b,0x10d56fb4a5294a53f6,0x74cbca4a29689c452d,0x24257d8a774de9ad91,0x64bed6b3f647726bf3,0xabca6229a5a8093899,0xa3ee914a47a93ba57a,0xa5294a4a0afb33e8ec,0x149552d55cf6c69924,0x8518b46dd1f1483d24,0xb5252e24a529494945,0x5feb9f6b769924a536,0xa5292e68daa436935a,0xf4c8523cbdc94a5294,0xa3da91ea328d5aff2d,0xd7c1c9cbda32aa9ceb,0x5232f73d5456f3252f,0x9fb4a522e4e2a22da3,0x94a532dd2fe7aa0e4e,0xaa5f62e52fe7c7689c,0x546fba352f7b6bdcec,0xf52bcffa42a932a32b,0x595381e1fd3e79a346,0x4b1751911cd128aa5e,0x8a96b66b322ee4a529,0x5a961a1762e8db4e9d,0x6cd8a396b941a911a5,0xa2e69cbcd59917d41d,0xc6b476c7fc495a34a9,0x552fb2b52896460c67,0xa71241a56d2eb5a8d6,0xda9176529b6a7869fe,0x6d47c459b14145a57d,0x813ab65e42ede3323f,0xbb3ce59adb5567ec93,0xd5445d67a264b7bab0,0xe57eb25f6772714bc6,0x5d685d9ea346deba96,0xf286ddf769df9a9d46,0x37f1a91c512028a8a2,0xe591d5aed2e4ad70b8,0x9f0a83aaedccaa5f62,0xae93aa1768e9c6ac96,0x68f2a3fe90fae520a4,0x4b460d1a74e396b53b,0xe3c2242d13342e56d6,0x48aace24a531236639,0x68d6b7daa1ff78eccb,0x3a4d5f6ad51df4aa6a,0x28992b3d879f1482d6,0x2368ee5ad1934d6e54,0xdadd47ee5991c31df1,0xaaf61ee25123b8b94b,0x26c1adfba0b8ee8a26]) (by decide+kernel)
def stopd9_1:=stops 40 [0x88bf00a8bf5c00bf,0xa400bf0098bfe000bf,0x3217e80017e00234bf,0x2fd8002fc004c97e0,0x2fc00a2fc0462fc90,0x5fce005f80f85f8678,0x5ffe185ffe045f8050,0x3ffe545ffe345ffe68,0xf17e22e3fefc8fe36a,0x2fd07e2fff04697f4b,0x2fc97e2fd87e2fff64,0x823f801fff0a2fff46,0x2e902fea0ff50817e1,0x4ba3f9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 983 406 [0x40403bc1f140da84e,0xd801d79f6128828434,0xe03e282e402d11db61,0x6c206983213e96fb0b,0x85f6c3b20f8a0ec470,0x2882ccfdaacfd87663,0x76c076a4bc3b402890,0x5dd732a87700b876e0,0xa46d1420305f341b62,0x43aeed8566054c7d84,0x34d3ef685f205ca05a,0x607743818772383620,0xe03bd03bc25f627877,0x2dd9543b403bf05c3b,0x436040803be35836e1,0xb9e93fec2530ee9a50,0xf80c803b85f405cc35,0xadfb0e340d8c0d380c,0xa840a03e7837003b9e,0x32102e71ccbd0950db,0x102e1e08f76878073c,0x785742acabf61e181e,0xe0f18fb170f140f10e,0x4dba840c1bcf06e496,0xf0c880ba0732abd095,0xef471f2acbdda1e39c,0xc850a2d97d8c1e402e,0xfb322e8e21619ad33b,0xd900d3c0cfc0c8c5b2,0x1dc81d88b65e1e48e0,0xd50f28fb0f1c0f003a,0xcc19fc6b2d0f2c97f3,0xdc0643ce01c403cd03,0x1e901e88e0f400f3c0,0x625e2e1ea81ea01e98,0x7cafde787ae7d9dc3d,0x5887dda771797bbd14,0xd400d000c9097a288,0xbd0c7d2fda77170d94,0xa03d905f0f6006a0b3,0xb09754bc1ee01c503d,0xb2c8621628f79ff612,0xcbd90f704fa82d903d,0xd980d440d040c943b,0x1ef81ef0e0f740dc8,0x3b8bbda7f61d281c7,0x3eafb97abcf0f580f8,0x7c67dcd87c407c21dd,0xe383e6190f94b07c80,0x823e655170fa09787c,0xdbfb095c5a2cbdadde,0xc0d48fb97a08858c5d,0xbfeee874c2d0e3c0d9,0xf1f8a375cf57687d24,0x12f3f16557a12c1b75,0x597a1d39b41a374193,0xdd041f3d15f1dbcf5,0xcb721f502e10380f00,0x43f16110b1cbbed08a,0x8684064e5990bec0ba,0x83810376036803551e,0xfb097ddf6872c07d63,0x457c5efdb2a87da3d0,0xb841003c2037611bcf,0xfd0fc00fbc0fb8b7d8,0x2ea06cfc58442c82e,0xc87e258328030b02fc,0x1c10361bb81b481ab0,0x981f91f61cf01c802e,0xa07c21dbbf43f41c1f,0x5590fd80fb4179787e,0x4321fc960fe00fdcfb,0xaa2e1fe12f0fec707f,0x5a0de0574de7a2be2c,0x110b24db1708240788,0xd5cfb0bf40bac3f16,0xe7c170e0c0de00da8,0xfe07fc0a1fe86b7ddd,0xce0c88020800045c07,0x3d6040404031c20101,0x7c55fac8bfd880a4bc,0xa01e301bd08c44f45,0xfbb7984b21822c05c2,0xbf80bb03f16110b28,0xc0cd00ca80ca40c30,0xe100de40dac0d600d,0xfa40f880ea00e5c17,0xbe08f459101c1018fb,0x20b2b745c20b01e401,0xc0bb43f11028102410,0x8165d170e140de80ca,0x81c33cf1034708180,0x22c20882080afd881e,0x54fb1050e788263841,0x830079406fc23d110,0xcb00bb83f166ebd17,0x47a2cdd170e180dec,0x421c020d01e639e0e0,0xc1058b32afd84b46d1,0x2afb0bbc3f11060105,0x81c39cf0df06441912,0x58e1068fb0ea4da1c8,0x5c40625e20e020d81e,0x5841f041e155441d0,0x84473c4211c915084,0x3ce038211e88b8846,0x37425b0efa843a041c,0x1006fa065a05e01f8b,0x3f6156568754072407,0xb1b3d2a577b91c4070,0xb5e8950848389eeb5a,0x4e5b5a89513d3884a1,0x48396f6884e084c1e9,0x50b56f910a43085008,0x42d1e88583842b1c21,0x886238430042f042e0,0x10c410a0722541608c,0x7199644333910c8373,0x75d8e1610cb99e4f4a,0xd0308643221482129,0xa778586086c086a731,0x7d10e03086e38c74f4,0x44391cef0b14778588,0x1810ec77221d02190f,0xc8394de83e1638ef0b,0x9b99d7087808541bc2,0x871e94e10f4e44352e,0x43f15f9da6f0b2410f,0x2b9d885947d1100718,0x8c11782f2f65dc886c,0xdcc84e004c27d85105,0xfd876807120b865c4b,0xcccef97b83ed3ee5ec,0x2211cf677b2a888273,0x44601e222822202218,0x8bd8b8449044804470,0x341130112c112877b3,0x44f1587fd627113811,0xa9388a41bc45104500,0x115811541150114c86,0x822c08ee6717b1115c,0xb808b608b43be5e22c,0x117c71388bc08ba08,0x190118c11881184118,0xa0119c1198308ca731,0x6c046b3911a811a411,0xf11bc5446e09c46d04,0x2398239023882380e,0x45c23b823b023a823a,0xde23c0cdb687c44a1e,0x23d823d023c8744501,0x7d1cf23b556447c0de,0xbfde43eedac847a184,0xab26d]) (by decide+kernel)
def stopd9_2:=stops 40 [0x4be3f899902ff7ec7f,0xe3f887902fce1c817e,0x2fd9102f9b5c817e21,0xf900bb2ff1102fc310,0x440bf201125f88205,0x3440bf20d0bf1840bf,0xa440bf2098bf20a8bf,0x3217e80817e40234bf,0x2fd8102fc804c97e4,0x2fc80a2fc8462fc91,0x5fce205f90f85f8679,0xb728fef07b783f9050,0xe21917c19917c24a3f,0xc8217e09917]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 1080 561 [0x770dfead7322fe5c46,0xf511f81444b19cc1f1,0x44800de23f8efb07d6,0x2418b624110c481195,0x82a71c243024282420,0xb22f2c2b98910090e1,0x28de288987db89ef56,0x8912391b26fb6ddd2c,0x1bc3fb624506f51ab6,0x86f3128cda72ac8916,0xac4512d0f7a23f0226,0x3e02468770f89183bd,0x7189466d2d55ec3ec2,0x247813590f0a201238,0x3c49204910df8e2480,0xe7f9892619ac46931c,0x70afb6b4e9bab8e1ee,0x2acabfb69b2f75da22,0x37892c092a07f68928,0x92e091c08b0058032e,0xd824d024c824c0b750,0xd9de24f024e824e024,0x49f1ccdbedf116897,0xef12883787c4a104a0,0xd6b22520d63625190e,0xda23e822d8608f4b07,0xf129c77894c094a399,0x91dccd6da778625406,0xc0dec89563bc4aa04a,0xe64efb799845c06c4a,0x28831dd66769dc3e37,0x399123c8fc45d032e0,0x12c012bc77895c095a,0xe7712c86bf0962321f,0xb1bc4b404b316b3763,0xb71de25b025a8e09ac,0x4ee22f0d6c87c4b804,0x7712e46bf3224806f1,0x54bdc25d0b5937b114,0x4f5f1244a7d799ded2,0xe025d8ac3eef723dbc,0xef549c4be0de25e825,0x8a62608260025f90dc,0xe842b03e2ee130c130,0xc1f5bd449239117c65,0x32f425c825910c4a32,0x32f4e6551314378988,0x9920990098e2d898c,0x813347099809960994,0x2670ef12f00fb36109,0x91cafd644d00de2678,0xb7e9df687c46006c38,0xda0eda26902688743e,0x7ba342308216826981,0x41de25e86f5b687bd3,0x7b0f7099e09aa07c4d,0xb071bdead37898c395,0xc026b826b0b6d59910,0xb6d7db99544d903e26,0x6d09486d9bc5da2310,0x5f559db5b684da0deb,0xe13743787c4dc04db1,0xbc2becbdd7688c62be,0x3f2f2f6bcab2f7689,0x677912245aefb184df,0x72db321f125c2f6b5a,0xe26f0744da16c31380,0x138877abea89c21bdd,0x228027202718cfe72d,0x61c27290c4bc19b38c,0x14a7787c4e804e704e,0xcaf2aaf89d41bc4e92,0xbeed3b87ddf0a54bcb,0xde1ffbb4ee24c05e57,0xbe2759e75a5e5dd79,0x1c8a7788d208a209d8,0x4990bba7aec51bc481,0xe27702768e7d097a58,0x3b87ded3379dc4c71d,0x28deef555f13a413bc,0x20df36278827807776,0xa3bc4f42ccb84f304f,0xf6b979755e6550f89e,0x2eaaeed9bc482168ae,0x9bd99a5a2640ef1268,0xbb44f61de6f5b4eeed,0x57a2419b75f1734afa,0xd5aeb689923bcb9a65,0x7172e28c9adaafaacb,0x913dc0f88e04311089,0x85c5193577dab7726b,0x3e07437b6643ed624d,0x7c8ef0fddf6addc9a1,0x6f6552be83ef6eed62,0x82219effb2de8c8a7a,0x9081847903e2388229,0xdfa27d827d0eb1bf98,0x84b316893816f46455,0x4ca03fef1b12fcbacd,0xfd709fa09f81bc4d10,0x7789fc1bc4f00ee76e,0x40037aac89fe15f41f,0x818ef1408b32e14041,0xf77ecb6a31e99543e2,0x1e80f88e4435a22212,0x9d0b6a31eaeed9bf91,0x71bc3f744d203eb44,0x9847c0506050505141,0x141c57133c66cb772b,0xde2848ef1b13a41420,0x3ed0b5a31a95fac87c,0x7c473045406c44515c,0x449e0b5a31abeed5b8,0xbb43e260025d025a0b,0x50a0de1f13d813c4f,0x5411185a68b4a6450b,0xa0a18395ba1f11d011,0x8d89823228705a50a1,0xdb8510050f15ba770f,0x6f144814445595aaf8,0x15f145470a280a262a,0x2392e59d0a2e1bc516,0x9d32add7a1f11d4862,0x54595321fbaf55fba5,0x8a23b022b0af889033,0x641460732a9bc48536,0x2c57c4c2051a0b2a14,0x14701388146c37ed13,0x5451e03e2850ef1474,0xaf8a4238520051f15,0x91a6a2c683e2918291,0x243077d44770457044,0xd13306b130c2c699ba,0x19142c13fc555f5acd,0x306e6e854bc5250524,0x20a503a14c8a4e7229,0xa5a0a580a560a540a5,0xc8a620a600a5e0a5c0,0x680a523a1429982990,0xa700a6e0a6c0a6a0a,0x7a0a780a760a740a72,0xa820a800a7e0a7c0a,0x8c0a8a0a880a860a84,0xe05490cc8a900a8e0a,0x4288054a19333cb823,0x3cc54b0c29301370ee,0xa9e0a9c0a9a0a983,0x64553055205512e8aa,0xe1b1550152834bda4a,0x1d0a155c15585a2aa8,0x5c055b055a05590558,0x4c814900cb81574645,0x55f055e05561d7791,0x640563056205610560,0x12f74291c566056505,0xace138a9853ebcc294,0x6d52c5611d0a70ad00,0x289ee8ad4358ad20db,0x713ad15b015ac96e74,0x7adeeb6d4368f2fe7,0x854d15e6f985291d0a,0x5a2b682b102ac0e853]) (by decide+kernel)
def stopd9_3:=stops 40 [0x64d0bf90c8bf18c8bf,0x5cc8bf34c8bf6438bf,0xa4c8bf6488bf64a8bf,0xb217e81917ec8234bf,0xa317e49917ec1917ec,0xc317e18a17ec8517ec,0x97e18304bf16b1fc5a,0xe18cfcbf0811fc3040,0x8f34bf1051fc414317,0x94bf0c2725f9e68fe1,0xbf11b0c5f8528fe182,0x2ffd0fe1bd17e192ac,0xc418bf0cdce5f99b86,0xb2f8305d97e2de18be,0x60b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 574 574 [0xf414a878685c9c2a5b,0x23856e054e39152414,0xda2b783710d0ac60ab,0x6b856d0d15ac96b677,0x3a1053e0ceda2b8075,0x24fae1d0ae233ccdb4,0x3942edcee629f860e,0x2b1d0a75ded70e8572,0x202ad0e153ce454005,0x418f0f15cc5a2b602b,0x80aa00a823be1da014,0x542052c1c8a75d70ae,0x15d864575055b03bb0,0x415e015dc6426e391b,0x3052d1cbafb15e815e,0xc1d8068ab838551054,0x8a883994f457c057b1,0x184970e8a5c19c3a97,0x52f25ff457e1cc8afa,0x29302bf8f2d4bc4980,0x45801c2ab024c82980,0x53125f74582191604e,0x8f79151466a85c49a0,0xa40a8c1bedc3ada24d,0x15941270ba2c18c8a,0xc3874e161415c0161,0x68a8e2f95f62c38c8b,0x247322c40670e849d3,0x99cf31520307da7d16,0xd615cc15981278fa2a,0x58b2df162893197bbd,0x276858d058c39eadbc,0x590058f058e11c9ca,0x940593055405920591,0x8b2e0d8b2c0b2a4bc5,0xb3ab49c58b320b3035,0xd31eddda70b1a0b180,0x32d8d0b3443d82d402,0x66c3737b65b1a0b2c7,0xd859c0ead6c6956791,0xe57d5b7dbe22d0ef97,0x2d002cf9ce2cf02ce8,0x202aa82d182d102d08,0xac6c5a621dde2d282d,0x67769cb41e2dec5a71,0xb3c0b3a13944ed3db3,0xd0b520b5005ac05aa0,0xc8a684bc9ca2769cee,0x2af6c8b56722d506e6,0xb580940093e17345d5,0x802d782d70eed0b5a0,0x2da02d982d902d882d,0x7c5b705b62c616d43a,0xb6e0b3e0b1c1d16e0b,0x740b72182d71eedf30,0x94205980b780b760b,0x16fc16f8dac9330b7a,0x5d56faac8b80726fae,0x358e8b860b840b823,0x91718735d461714171,0x346dbfde4d10d59957,0x8b940b920b900b8e32,0xc02e216f8b400b1e3d,0x346b2ade2e602e5816,0x17441740173c173817,0xa82ea02e996645d215,0xa6b285d61e5a7af62e,0xb40bb20bb0385d7096,0xee82ee06176ce7ef8b,0xf1778c72fb7d42ea02,0x2ab0b70b64b322ef82,0xf8ede2f09cf8bc07be,0x200bc60bc473ef2d7b,0x1edbeab78ba60b420b,0xe705e605e505e402da,0xea05e92de2f416f7c5,0x637d4e255bf6eefdc5,0x80b440b223d8bd80bd,0xbdc0bda05b60bd20ba,0xf782d50df526d4e250,0xc5d40dcc5f105f01c2,0x405b8059a2b8d87af7,0xdf50be60be40aae094,0xb537d58ede2fa82fa0,0xd182c902fb82fb1d69,0x17e417e02616e8ab22,0xb58bf613559b1317e8,0x1aeab7c5bd2c66baae,0x22d202c98745fc05b6,0xff0ec5fe05fd191a33,0x70c18041800b7c9985,0x84ccb460219e66b1d1,0x282e58666c3020301,0xc0e0c0c32763]) (by decide+kernel)
def stopd9_4:=stops 40 [0x8224bf1018be1018bf,0x317e18217619617c1,0x8717e19a17f20317e3,0x9517eb8317e68317e1,0x9317fc0317e19117e1,0xa317e48317ec0317e1,0xc2fc33c317e18517e1,0x31fc3282fe7062fc37,0xc1ea3fefe8ff987f1b,0x6402fc4402fa005d97,0xe2fe0342fe4402fc,0x2a2fd7402fcd402fe,0x9402fd8402fe0222fe,0x20462fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 792 1522 [0x1182418202c7b5bfdf,0x2d6ff7c60b060a1947,0xbfd286dfc1663441ad,0xc1e7be307030683061,0xef9318481844184030,0x5866de30a830a03099,0x186818641860185c18,0x230d856fa0dbdf0248,0x8bf1f7cc30e00510cb,0x200b7ad8d19d11b06b,0x88087187c187818740,0x884e706bcbd164caa1,0xc4a0c4813188c18881,0x5e5e88c500c4e0c4c0,0x8bb8c58ca8cb8d9883,0x14321e09e8a78ae8ba,0x26eb15ac9685fb05f8,0x2c1814180817f417f0,0x480f1874186c184c18,0x316831603158315031,0x903188318031783170,0xbece31a831a0319831,0xe06c0bb118dcb0c6c5,0xf3ba9724e2b7123362,0xa358ad64b431c1666d,0x187818505a02e84dd2,0x5d1956de31c802e88f,0x1e031d8b463a062900,0x18fc5b18f818f43a3,0x81904e668706c4190,0xc7443b232198a51d19,0xc13b7c64506440d6f8,0x8315189d381b20e8c8,0xa191924b0c905be323,0xb32ec69eadbc06e064,0x16d1751b7eee2461c1,0xd43e27592d1dd4b927,0x61f061516dbe03704d,0xc5a32396fc380dc53c,0x32696fdd8c981d192,0x2e2328032780d40327,0xc4a99e0a9ec3dc0da1,0x18ac655194477edecf,0x18706d4bb17b0f1948,0xbf71950194cb5bc589,0x5bcec9aa87c46b24ab,0xb21c0762efdd91954b,0xb603b176de3290b463,0x961958b7aacdbedfdb,0x40cb200e60cb03232b,0x5c88becaa32d96f8cb,0x156dd8719d1735836c,0x51ac42b23abbf7b7ed,0x62c00733ef6f3b2669,0x7465c2de3258b463c0,0xf197c6465e065d1db7,0x7c3836e2a330833016,0x993c65c21f1f87d3d2,0xbddbab30a30e0dc02c,0xc13c3a866306622ca,0xa31e90ec8cc80c2c0c,0xadbdacedbe3328abdd,0x21319a0646672c3330,0xe7b06e4164edf6f8cd,0x4f0da66ebddbab3062,0xda31f0316830b83038,0x6ce81ba36b2abd1930,0xc5c0cd4338653de6df,0xeab777b6f8cd80cd60,0x696f271e666ca81bb0,0x6f061830ba3a337033,0x9c419c018fc18bc646,0x919d019ccb79319c81,0x8b7f96c681bc06751,0xdbb7c6303ef8555d01,0xa33c833c033b833b06,0x9309ae4945b0a06f43,0x6be81be064d0631061,0x308a19ec30cf41de66,0xc19f819f418c86467c,0x43234083400a9319f,0x6b16ba81bf0683098d,0xc633061a307abaf6df,0xde2c08b5b56620e002,0x3d0d0a0d08599549ee,0xc683234316f3b278,0xd100d0e5bc64e168c8,0x68b068a15b7ce8d120,0x1e131a381a341a3064,0x6a60f458ed6d03820d,0x8d221b98d203bd970c,0x41a501a4c1a4877b3c,0x18697398d2c4bd91a5,0x380d360d340d320d30,0x3234f834f034e9c8d,0x1a8c1a881a84978d4,0xaa01a9c1a981a941a9,0x41ab01aac1aa81aa41,0x67970d5e1991ab81ab,0xf7c6b01c34d982d326,0x65d1ac81ac4f7d9373,0x46b606b51930d680d6,0x7783ae7df1a801adc6,0x6ba06b91937be35c1,0x3feb635e835e1746bb,0xe351035083480e1af8,0x433e09435f83589cdb,0x1745b3bed017430d7,0xc1005d16cefb651b00,0xa36106646a313e7fc6,0x40c7fc6c006c3303ad,0x5302a1a9077d5b646c,0x37036383631767fc6c,0xcdbe35303528ebbda0,0xdc0d7633e0343591,0x24878d905ded3b8d8a,0x80570743538e1a6c1b,0x2c66de35409f1b28bb,0x2801d81b3017effa1b,0x3983670c8d9a72b71b,0xbfa86a91c368036780,0x1746d31c36904f1b44,0xda25fb4355036a836a,0x7e53de4ff8d560d240,0x356034987ff68dac33,0xc2fbaba36b8c8d6672,0x6da06d906c106d806b,0xa0d280db83236d87fc,0xbeaae8d5]) (by decide+kernel)
def stopd9_5:=stops 40 [0xf6c91fc2ec7f8028bf,0x2fc4ec7f2bf1fc7cc7,0xf82c45fe20892fc462,0xfaec45f9ac45fe2085,0xff0c45fe2445fe2545,0xfe2c85fa0c45fe24c5,0xc4a0bf9d88bfc41325,0xf1fc5bc217e2de08bf,0x45f8b79a2fd2c47f11,0xf8b7a02fd2bc7f16f4,0x2fa3f8be85d97e4aa3,0xb8fe15e3f85785d97e,0x1765f8e28fe6763f92,0x20bb2fc405d97e966]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 540 1757 [0x4ae3cb18ca8fd4b246,0x908f871b9978a28fc3,0x3173fac84627c14e67,0x47a32e36d3ab556792,0x81080afd64b9498b98,0x806dbcd31fd4814108,0xbf592e4b99399d4204,0xde604809a54875f552,0x3231849c2b8499e7ee,0x8d3f5322d7d94a8acf,0xcca76b879c78fd3cd3,0x24ebcdb64362e781e6,0xd7ec34e0480562e331,0x5baf37cb5e8e376f13,0xf9256804090153bcc3,0x25a6febd42376f3926,0x900dc5c6f995a6779,0xd4372fe261f918abc,0x24060d35a6ff381202,0x294da28977f49d2970,0x65c988ee4186ca79e6,0x8b3f2a09088a95a77e,0x899864af3d483365cb,0x918978ea47499e64a9,0x65ccda52471d6c4b7f,0xeb2aea749abb53445e,0x2b4e453cd9552c7914,0xb77e64a8120266d25a,0x9ced29e69323ab8e3e,0x6e727a723233b71284,0x6e290a5b40f3b4b9c2,0x4be9907abc899181e7,0x5321d0a7948ba4d412,0xd852664b90f919cc92,0xee7cf5f2417406425c,0x49c5c6e2665c3017a4,0x9884843ccc8180a59e,0x2e211e4ac4d4543a64,0x97211f001230156188,0xca2533cc3021db7b5d,0xcab25cd2ee480ab2ec,0x2601ec202ac2bbe48,0x5b01ecdbd96cb980ba,0x5475525046a0468732,0xa529e4898a32954a65,0x294f2403d893125524,0x9d68299373ae283031,0xc4c3755924bdf97138,0x3fbc996f6645fc93bd,0x9e658d2c755dd06086,0x32071b3ee2d14bd267,0xc7f8fcb263d14d1559,0x992e7ced9b209c8a58,0xb151171e8924daf9bd,0x61bb789ebea1a72912,0xdc026569bdcee6e48e,0x49dc]) (by decide+kernel)
def stopd9_6:=stops 40 [0xb2fcd05d97e102ecbf,0x17698bfe01765fa20b,0xbf0bb0992fd005d97e,0xfe1da3f95e8fe176a0,0xe3785f8fe4d6378b08,0xf86a842fc106a97e17,0x5517eb8354bf341aa5,0xf401aa5f86aa22fc35,0x882fc405497e1ab90b,0x2fc412f97e1de3f877,0xc405297e10a3f88085,0x16097e1a23f880d12f,0xd97e1fa3f87e882fc4,0xf98105f881e32fc419,0x237fcbf302f98104]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 534 1906 [0xfc855e5e26226fb926,0xdee773732046ede261,0x75ba8cb8d0d81762b4,0xb91b901761da069ade,0x6cc45c5ccd988b90c4,0x12a6251265e205d9ce,0x312a4c81763ddc2b8d,0xf215ce952b1266a2e2,0x54ac48c662c62cb05e,0x4cc58c4c4a998b1893,0x3942679203942e6e6,0x94a7924f3481322592,0x42e4b9a5c4624c9252,0x671f9902141324902b,0x24b3cc80ed1c24e2d1,0xda1252cf3203b44a79,0x89a2e5f124a3a79901,0x13a04944b469f5e056,0x15a13cbcc36b24815a,0x40ad1c9e727d7c3208,0x568ae2e07cbf246fa0,0x3212f1371579be7e20,0x22e67128783ca5dad4,0x7943159171726238eb,0xb25c9896e4186964c4,0x94ec794d13b6317734,0x7671767e5cb889e501,0xd126feca3122413f1c,0x91164b9dfe493f1c75,0xce320ab0276d4516d1,0x388261b2426d026c12,0xc380c344817c104dc,0xa38a3ed65671699c7,0xb9a76817c3974ce386,0xa20db202f8da4af2c9,0x2eb252e67196974490,0xa0426d026c09aeccf,0x5d6a0c400c3c4dff23,0xa2009b409b0c765dca,0x25d15e593734dff20,0xddaa77eb3aacee825e,0xa7df4eda5294a6157f,0xef978a98b38ca05a24,0x22620abbcfbf64c3d5,0x44e2d1bbeff2f6d062,0x62eab2ffbec9b9c47,0xdf8baa9fad3a831203,0x6c98fc992452b924a7,0xc671d290c4c4c7fc90,0x26eb38e8b51b5ca0c1,0x91534498fd567937d7,0x920c7ece3f3624f2c,0xa608a0c545597a418a,0x68c40a13df4a5ae9e3,0x1c40bc12c5e4604674,0x62c59980d04bc4cc5,0x54240508b2d41b55fd,0x18b81841d694a5524a,0x7405e11055955bcd32,0x2f0217aa050845fd26,0xb64ca5294814225290,0x137b2a423]) (by decide+kernel)
def stopd9_7:=stops 40 [0x828c417da05f11a09f,0xc4042fc1082fc45c2f,0xc4342fe4082fc6082f,0xc4222fcd082fc40e2f,0xe9082fc4262ff8082f,0x1325fa0105f8808d2f,0x28bf2420af6020bf10,0x17e19e20bf1028af10,0xfc53c117e21417e23e,0xe38bf14f185f8a7842,0xe917e96a3f8908fe29,0x881fdc247f1c71fc53,0xfe4463f8f78fed963f,0x41125f94b8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 785 2091 [0xda8ddbb1b01180bc99,0x2962be32fb18c88cc8,0x10cd0630325225a28e,0xe41f041e8d641e0046,0xd9210421009b907e73,0x42284220421842104,0x248424042380460423,0x9094128b32fd85f8e4,0x1382134c642604259c,0xd023097c850084f192,0x974852085105e462cd,0x42a94e046042a0429,0x42c042b842b177c0d4,0x66213a916242d042c8,0x939a6faff7e1463c5d,0x42d962641e05afd869,0xf65d06323242e00d68,0x26f1ffbe42e92fd3fb,0x5f085d3df549e9c85e,0x630862086129c86008,0x4331e747c865086408,0x351621a421a0219cba,0xfef90ba10d810d6324,0xd857ab4e5f5790da47,0xa6e6ffbf0a31e31f09,0xd04c83d083fb0d3079,0xd5f0d57bf115597418,0xf8fcdc86e3df217497,0x1c821c421c021bca6a,0x4ee10e810e65d8fc52,0x18fd7c4d26d428bb68,0x107c16b61eb5b41149,0xf2831b03092d1f9084,0x9672ba54354b6cbad,0xdf590ec6390ea10a21,0x7fd7c90ee10dc10be2,0x110f47243c843c0dfc,0xe43b8c90f606381086,0xc7e43f043e9c90f847,0x16863a1088173e76cd,0x220822048fc880087f,0x5910a6391081106599,0xd27d448c7c27839bbf,0xa107e16ba1bb8fd8c4,0xb6cda8f863c0614108,0x10a4109872bb54394,0xf9bf5ddf243f91f90c,0x62e642880887088623,0xcd3121182c70e31237,0x736a21440cbb1f90c7,0x1428c38b9e91121110,0x88a1955ee38640108e,0x8422308768321088b0,0x784470a911a47e5f21,0x432acd912211203244,0x890de4be43110e5064,0xb8646132d4d1fc28dd,0x93398fc89231fae3f1,0x204c88960895089408,0xadac5bffbf0e37a219,0x30112e438b219284cb,0x1731f864c4dcbea91,0x68cab5c9132064e109,0x80853838e44d11fb,0xad3ae168328030b084,0x8c214c2134657ca882,0x1c880087823f21c021,0xb14c63f6792264bbf7,0x42485cf9daf489c089,0x9d19e78e4430d61948,0xaf71c8a0089f089e08,0xe14315b18fdbc656ad,0x6a0ca80c30210429ff,0x21385f6a21a1bb52b8,0x1c21f021c421902150,0x6561144114232afd22,0x4530a914a114811460,0x22a4c7bb9150324538,0x6e4329105065832abd,0x70cb4576c9997c8722,0x22ac16522a80288a74,0x22bc22b822b422b0a7,0xc4a722c022a8028827,0x6e647d7ad028846e22,0xacc8aa00a239c9e9c,0xc1e45a04598e579164,0x5603645a805104550c,0x916e014403c8b615e0,0x322e01795b078dcc6f,0x2f245a8372ad91727,0x8bd16c8bc1c45d845d,0x8b008bf1c45f02dd98,0x176e23042300e40ac0,0x118863b24619ccc461,0x8e118c118a0192115a,0x908b119c72320e7991,0xe48bb08ba08b600c,0x402203992324230423,0x8cb08bc19c7e7c919,0x73cc8cb08c90564110,0x388ad08cd31d923303,0x7a116e0144119e119c,0x30671f9e6ce3918411,0xc67923407199028823,0x7fef84dc3828839230,0xf1fdf0cb817908b3cc,0x381978e2264671f98f,0xa93f9988d131deb215,0xa2809ac8785103d5a,0x62348c7e16b86a0a2c,0xd508d4157b0fe64698,0x12833031c8d708d608,0x1a43dc794e80923dfe,0xe48d9009208d81c2f9,0x490ab7fc7e7f72368,0x3ae0e833106e46d98e,0x1ba11b819eb2a85194,0x2378f7e9d564df7971,0x46a0e23482380237c,0xe9daede27afebcc049,0x7a723885a2abc8e111,0xb48e308e1009215a7f,0x47394e473047284720,0x6e]) (by decide+kernel)
def stopd9_8:=stops 40 [0x92fc604497e10224bf,0x11298bfe01125f8e08,0xaf0890992fe904497e,0x2251fc227e17e28224,0xfdc447f0fb1fc26c7f,0xfc62c2fd6042fc12c2,0xfd60e2fd6342fe42c2,0xfe92c2fd6222fcd2c2,0xb0585fa0585fac08d2,0xf9e78ffc023fac145f,0xf181465f9058ffc063,0x8e2fc28da17f2028cb,0xeb828cbf341465f851,0x465f851a22fc28d517,0x4828cbf601]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 521 2280 [0x37cc0490523efb92af,0xe4b45a780b5dbc4c3f,0x22cfa6b02a4569fdd5,0x522d2024890f3abc09,0x5c42c7fc8dd3f75781,0xb903322cb7a95898c4,0xa856e859fdb9724b44,0x31a8c7ee21796ff6fc,0xf6e95bcdaef52b12f1,0xf9f0ddad02a40ccc67,0x21125797a05485b767,0x945e9724a9320549f7,0xe935486e2f3372ce04,0xd019a0ccff3d1c11e5,0x5c92af543812513a25,0xf0604373036c4b2e7a,0x902044b29481b61326,0x2a83ec28809262e64,0x294a40810aefa64270,0x7be6e69717893294a5,0x4cc95bc9219b0c8100,0x1a8b9144928e667972,0xe035c113fbfaf30100,0x436041129538100066,0xe9c86c4204004f4ed6,0xd5fa79c9e6e04008da,0x41eaf2020860810025,0x707be6f988c4080114,0xf8d93855f895010006,0x85b9b810003d5ed75,0xc91ff84944c8e2e202,0x372adf3e437ce27419,0x8d7edfcdd6f9fe4882,0x104104833a36972ca4,0xece7ca68bbeadb25c8,0xa635ff249bb020820c,0x11e71ba0cf08fcd44c,0xddf3cf9840822bf1b2,0xc14400c090f202089b,0xc7e433d094454c5fc5,0xaa2ae29e49c13804f,0x74c0410a630638e19f,0xae30e3f52c97219f8,0x18fbe0400aa30a21a0,0x2c8c48925bf86824da,0x24b3cf90d087bc8104,0x3430afae7cae8c68fd,0xed26af246e64dcce84,0xda4805132e7999526c,0x989939527cb88ccbd2,0xb95024c5b4dd2e7cb9,0x59bdbf507a30f28f70,0x1260876aa664b6923d,0x930b6812617d65530,0x3282059177374fbb54,0x796d9b00a154c1e409,0xaeabcb2537759eabd8,0x32aa5e95d655e5e884,0x126104a6cb1eabd279,0x70248951d559e0f3c8,0xca]) (by decide+kernel)
def stopd9_9:=stops 40 [0x22fc28c517e14718bf,0x82fdd0c2fdd042fdd0,0xa2fdd0e2fdd342fdd4,0x22fdd2a2fdd2e2fdd1,0xea917e2ca3ff61fdd2,0x642fdd202fdd04697e,0xbf74c0bf383d9c1fdd,0x7f7428bf7518bf7448,0xbf04e0bf0eb1ff814,0xbf90e0bf18e0bf08e,0xbf34e0bf1ce0bf68e,0xbf44e0bf54e0bf5ce,0x7e81c17e11ae0bfa4e,0x191c1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 560 2403 [0x5301264d95d655024c,0x7e0a2f44e3cbd4fd65,0xafdd4eb2913270d144,0x9cdaf5a4e24b049a53,0xfba9d45e849a79e9c8,0x91323107868c534b83,0x39beb521f93581060d,0xb50d1c5b57903c3f37,0xdf6e4c11b9496f9edc,0x1ca405d0c95b5a4e49,0xb3b73138b580b241a4,0xcc4e486921326d4c4a,0x248869415dbb6e9d6e,0x8326ed6b93b7508106,0x2530f55e869672901b,0x20c5f164834c1df27,0x508403b02fa76d261,0x6b9434d099028424b2,0x93c07305f4dddc95b1,0x20390970869c139524,0x449262e649e7c7893,0xb8bc8c28cd8b249e49,0xe8a18a98aa8af8b48b,0x5f732948bd29d09489,0x52957ca24592e79989,0x124dcdc2463a869e12,0x86a21504a443500993,0x84c9925bfab812d14,0x3192f099886a413205,0x8e28ed8934bb8c4835,0xb9709b9b48bd8c98da,0x486a8328160d87c24c,0x631a33635236637a29,0x6aa25294a52ca2e230,0xd9540a40c28e2b63a8,0x22ba29d310d58dbf3c,0x142101421010a19029,0x860a68b08ea1ab84c8,0x44e86b011999fe9030,0x199e4a7fc054459470,0x1f9121e83591967927,0x794be8e24ec11c31e5,0x35a35f2764c3213731,0x8cc24cae9632d7c44c,0xafa824d20f0fc9293a,0x3d086b603cae96323b,0x82baf35b4a40840e91,0xea35b57af6e477e86b,0xd74dac9952ebdb9284,0xd783bafd55936a4120,0xebdb91dfa4addbb520,0xb2081081d2b10d7cbb,0xb26786c043d57a5b7e,0x9e55db02102c0b5a3e,0x31081087dcc4483611,0xa9249e3db559e4996,0x57193dc4463f7461b1,0x4110d8c7a9eb2c7dd2,0xb21ab2654eea810210,0x1b28753f5564db75a1,0xcf3d64d21b30ab7f7a,0x986ce634edaa]) (by decide+kernel)
def stopd9_10:=stops 40 [0x8ce0bf24e0bf60e0bf,0x3ff21fcacc7f14e0bf,0x85f8cb85f8b98fee26,0x85fdc1c5fdc685fc8b,0x45fdc545faeb85f9ab,0xc5f92b85fb0b85fdc4,0x85fceb84fdc145fdc8,0x7f0528bf17f045f822,0x2fc1042ec10cc97f28,0xc35c7f0d7045f8219d,0xad17e3e23f821f12f,0xa08bf0cb1fc106597e,0xf820872fc10f597e1c,0xaec117e10e3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 908 872 [0x9418359404133cab77,0x51405080749935c75a,0x85d7b6ab3cdc945148,0x1f59c16b528345a501,0xc4d9285423a5158515,0x45c145a13e4a2c0dcd,0x7328c426c9460145e1,0x828d428d028cc31464,0xa0a390a383928dc28d,0xf428f028ec214064a3,0x2904290028fc28f828,0x1829142910290c2908,0x24f971490148e19929,0x6fd1b99329247146c3,0x3429305b9496149433,0x7296edfa293c293829,0x2928e51e51d8e2940b,0x520a510efb74ea2144,0x19e6628f0b428a530a,0x432acdb945289b4a54,0x3d1c37b728a5619295,0xb4f2960bbb728a570a,0x2ce4a470a3e2d0abbd,0x2964da77295c214829,0x3f1c51b052d90f2968,0xb7e8a402d0a297054a,0xca5c0a5e0a5d192930,0xdca602eb252f96fd2d,0x298c2904714c414c22,0xa54a660a651c53204f,0xd0a630a4d31ca422d0,0xa2e19579b728a430a2,0x7192938b7eb998a440,0x4852905340429874a6,0x360c94d65b94535053,0x94da1aef2522851785,0x48c14602a53785370c,0x538052c842a05279c9,0x968294c29c4276fd32,0x1dde5399e29c029c82,0xfa9794ea615453a12d,0x429e0314ee14ec6bd6,0x9f0215429ec29e829e,0x9af8b2729f829f4a72,0x6c72e8a732c540053f,0x1bca2a0497a3249c21,0x860a850a840a830a82,0xa8a0a890a880a870a,0x8f0a8e0a8d0a8c0a8b,0xa920a910a900a810a,0x970a960a950a940a93,0xdbf44540053f88e2ca,0xa68563654c9e2a6077,0x70ca981d6fd13dd6b2,0xf44f4e54d8647d7cad,0x75eef479794e6796db,0xb6be4e54e14e42c069,0x708a9e0a9d1cca29cc,0x2a842a802a7cf3bc56,0x154a1548154615442b,0x1552139550154e154c,0xcaac0aab21953e1554,0xb4e6ef4797b9b56a6c,0x72557842c8557062a,0x3d54a9564139562156,0x2ad02acc2a80778ad0,0xe42ae02adc2ad82ad4,0x2af42af02aec2ae82a,0x82b042b002afc2af8,0x61952f472b102b0c2b,0x4e84e56294faf30a50,0xf158c619442e054f05,0x286b2b242b201b2b1c,0xc1b96563186513dd2b,0xdc4eb70ca072b302b2,0x153e153037d454084,0xede0e420df8158c154,0x11c2115410ba0f640,0x59c159a13f612cc125,0x615a415a215a0159e1,0x5ae15ac15aa15a815a,0x815b615b415b215b01,0xb7c47d795bc15ba15b,0x5638550854c85411e2,0x7cae129cae0310a34a,0xb8c2b8837cacd3c8fd,0xad51e57282c32b902,0x54182c1f5f2cacd31,0x7303d98622a8856542,0xf2b8c2b882b383a8e5,0x59c18ae736eadee77a,0xa456f73b9bb8995d01,0x74e57605758575062b,0xb41ed03097610df5f2,0xbfde5c4caee0db592b,0xbcaf011ccab257786d,0x9ebe57914e57898956,0xe6159e15460d950a78,0xdb716f73b9b95e815,0xa8af5193039dcdcacf,0xead12f0d4e899579c4,0x2a315ec23ebf6fc9b,0x50e150c13d7caf729f,0xac90ac80aa40a9a159,0xc21781c88c0e856908,0x4b394f24a4238822a,0x7c057a0579856804fe,0x5a795f615f40a57c85,0x57e9af2b40c0e8afc3,0x105808580057f857f0,0x288e42a85820581858,0x8312e9caa50a883c58,0xf5e5840ef960e5fd45,0x4d7c5b3effa2c2434d,0xf215f04dcae41df2b4,0x181612161616145395,0x6937965688efe36796,0xe1972685bbe0f4e58,0xf458805878f44bd08b,0x1458606e6ef96225f,0x899cf96243beae367e,0xaca8a0a891dfc74e5,0xe1dfb42b5045650553,0xcb1611cb150b1429ce,0xc55795a413fa12d07d,0x7f7c068b0b0b0a29ce,0xa78656917ed162e5d5,0xf686e58c8afeee2c60,0x3d3ebe4cb1a0d4fafb,0x74316386014ef96362,0x9516789ebe58f1af2c,0x3b14ad3300a94aa72e,0x17f72c802c7ca72be8,0x72c843b9656998055d,0xf4e59108e42c03707a,0x98f77cb090dafc06b1,0xa815951a15186be591,0xca43c0a8ad409fe08a,0x3e539618161215f615,0x1815164863c7964016,0x31e59314e5928d656a,0x94859414f37c0a8b27,0x2aa7c796543242c85,0xe095c78f77cb0c0dcf,0x2cb42cb02cacc0e84b,0xb2f303ac78f2cb8a7,0x32aa4564e54702cb30,0xa95aa1347d7cb3129a,0x432b54d7c9ddc7b757,0x14e59a06d796661664]) (by decide+kernel)
def stopd9_11:=stops 40 [0x117e30117e08434bf,0x8117e08717e09a17f2,0x9117e09517eb8117e6,0x117e09317fc0117e0,0x8517e0a317e48117ec,0x22fc17c2fc33c117e0,0x5f958842fc1282fe70,0x8fe45a10bf883fc408,0x1fc30c217fc0e3f916,0xc444217e32610bf3d3,0x30217e4ce10bf1111f,0x11517e68217e11a17e,0x48217ec0217e11317e,0x10517e12317e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 1204 2869 [0x8af153ebcc44c89f5f,0xa11d70c49a323689ca,0x24f5f271411c6ee3b7,0x296e506c09694a5386,0x2e82b58212048faf23,0x946c45c6472ed5c340,0xd0daa3cac7986ba32e,0x5d11faf953e08ebc05,0x16d449017447a65b80,0x7063a8e4e24a958362,0x5c6f0edd5bdcee6e03,0x75e4c91cc37d7c9d3a,0x528d83644bd7ca9ecc,0x9dcdf9ce899c75692d,0xc48ee1b938db7077b,0x30bda27af953ebc06e,0x56c1c41d131576ac1b,0x535553d57756bc06e0,0x77183153e9e1aa7c49,0xb82b1d69e8a2b63cab,0x6d0969a796bc8ce01,0x4eefa324709d426ea5,0x471ddc69eac66fdfdd,0x91277e9f183b3d3457,0xcefebe0ecf71a6faf9,0x50c3aa729bd3a84945,0xc0761c44d13b4ac1b,0x2b14f557dc91d34e77,0xa3755fdc07229cec57,0x5f263736be9dc03b07,0xe467b177c073091e9f,0x155d941b62593d7cb5,0x1cc474e7637e803985,0xbad8b58d3dc89d8ae0,0x6091dc37a7700e65df,0x3d7ddf2d7918072007,0xeb4a4a56d60db865d1,0x8e38f1f4f9fc3576b1,0x2e9e1cde9cdc5c0390,0xfbaa1b8a3a564e0dc0,0xb757a9371339e6afda,0x396be6d7a61b89ddc7,0xca9f5e65b12644fafd,0x1bf8265454a4e0dc92,0x6fee3aba7eac0abf3a,0x4b89ebef632e38f247,0xdd82aea183741a949,0xbe4954359e86e48faf,0xea373b6b2068b92d79,0xa4893b5e4a501482f8,0xaf9b5e0520e11b9db5,0x460d03761af437a727,0xe54f84d097e06ee15d,0x691bafe29492b463a8,0x265c129127256c499a,0x6104e24a51e9f5f2a7,0x35a0de073513d7f5e0,0xca3a5e6bee1bc05ed4,0xd01843e8ebf7a7d7ab,0x473158fde9d8475e51,0x7a1d744f5fd7938929,0x98006f218546b50d83,0x1a2a28c769bac7a968,0x28d0e38e7c5ee77cc8,0x169a73514313b6512a,0x426081bd061d3306f8,0x7cee6fcc83a2aa91cc,0xa7231392765751929d,0xf05953932712524faf,0x7cbe837b0d2a86741b,0xc594b454d6bc997143,0x5ebdfc6197144c6f8,0x98406f81a34cc9c1c0,0x448e927afd39d8dfe0,0xe88ef8d39294762975,0x9513bad12fa89a53af,0x524faf9b5e6a24e2a7,0x36b070417af3132712,0xcc5a5a26181be86fd3,0x1f51c7226bee4fd6a4,0xe2b6346376262d13e7,0xb7ba4368f2fe776be7,0x14a4cea8621006101e,0xf5a030836e57918df,0xf81af0b9e494cbddce,0x707fcf257e8746666f,0x7fad06bc31192f1888,0xdcf2f7534a5a8a8eaa,0x952e7a792d2688c5ce,0xc6a43aa22b4aa97f3b,0xe63b17125294f3d296,0xce431206fbb79b9d9b,0xfc1b87e4d5e4971d5b,0xdbfde4df76d64c4e0d,0xad732af2e264cab246,0x52175e64714d170dfe,0xf4312802e85ce6fa3f,0xa58a074ed5c558d56b,0x3480ba130fc95ee71a,0xaaeff32300e4132e48,0x5a757177580e43d5ac,0x89801cc0108baefabc,0xefce4af1edc3b1c081,0x7cec0731c0dcda97eb,0x5eb22e0fc990dccaf3,0x173edb4d6cfc74177d,0x737dce75035aef8c4e,0x95793be1f8367b8d3,0x257bbef499dc29c1c0,0x1b3dc6e7f9bbf8d9ee,0x3c7a93671727addf57,0x49377387e4ce98c501,0x65915b72bc8c6f87e9,0xb685ce6fadeb01e75e,0x3597d6ed4314802e82,0xe4af76ea6ca075a55f,0x191be02e88f2338987,0x8987e4af2e70174324,0x1506fbb79b9db388db,0xe03984ce2e1b91d5a3,0x17384ec43f1abfbfbb,0x6e6fabde4a06ef8c56,0xbbeaf80b83f06cf71a,0xe6173bbeaf579039b,0x3b88dd7130fc8df230,0x6003980211755e29dd,0xd7dd5e3dc076381831,0x3103c3f263773cf53c,0xebb726e620f712bcdf,0x74198e080c5a130ff1,0x11108974a708ae1687,0xf9237d21a029079197,0x8b80e04d4d446e76bf,0x86f750dcb9cdf02901,0x73b5fe4e37c0a4123a,0xabc987e637c0a41823,0x8e8cfa33622219ef1b,0xee9d8bdd2e57f35b14,0x1b53730c5e0d87047b,0x724bc526a31de7257f,0xf3b92af0fc991a83ef,0x88884b930fcdf03084,0x4df4b280c223c6b456,0xd0e0cd5247eeafe604,0x6fa594fc501840c602,0xcee498dfe0fdd5e662,0x2362228ae1f9be44d3,0x5117b9db5a6152e36a,0xc76b99a30c62070863,0x5798945ee76ae9851d,0x26b2]) (by decide+kernel)
def stopd9_12:=stops 40 [0x8217e13e17e19e10bf,0xf683f8588fe11417f3,0xbf9030b70bd1fc22c7,0xbf18a8bf5c30bf3430,0xfc0617e16630bf1888,0xc2fc607c97e31317,0x992fe10c2fc6642fd,0xbf137185f92185b8c,0x7e312f4bf18a0bf9c3,0x23824bf1951fe40ca9,0x5997f20d17f21a16f,0x80bf2951fe4262fe4,0x816f20264bf9108bf9,0x2548ff20516f21]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 828 1094 [0x979e18adb0bc01990b,0x83460706068e0fcef9,0x9ce6078b4c3191bf51,0x671822182007e7656d,0x82807eaf304c266090,0x2660b860b00f7182a1,0xc0bc1199d21660c0af,0xdf19792178c1be4cad,0xc82631992e60d17ae0,0xc1e42cdf2fbc2b7021,0xbd00ec52b74265e10c,0xc191c1f97b817b02bc,0x84c6343b1a3068c1a0,0x381836130fd5e76382,0x1d97d015ba183a7398,0xcc0b0c1f0c1e15fd8d,0xf71842184007e637,0xdac859be6266118611,0x7a24df52656f05e18c,0x32f742f64c72f54fb9,0xde168c6a35f7d460d1,0x1f981818027dcbe90a,0x1b905d0e9a396cd6e6,0x87439984a184878543,0x30a430a0309ce4c260,0x31afc18e015b88ea95,0x5861505f21e1516807,0x617861706168616061,0xa06198619061886180,0x60532af3ce0ca64c61,0x6e186a6dfef26fab5c,0xfb28c61b861b0cb38c,0x1d861d1c9872187073,0xc41144bfa30f0551e6,0xea7318e4fb2856f04,0xc12fa126411de11701,0x87e187c187a15c0141,0x818861884188218801,0x6057726228c90e8188,0x59e6df988e18c390c4,0x23c021d813142fa951,0x4939989017ca16823d,0xc4d0c4c0c4b0c4a0c,0x314431406fcc4f0c4e,0x7243b83600618e8773,0xa2141e12fe12a61266,0x18a818a6189018a414,0x7d3462b862b0df98aa,0xbda9662c0b6e951854,0x49bf38ff4d4d898c38,0x624730feb3124c730f,0xb618b47d3462c869b9,0xcc1a5a112f5eb5b718,0xfc1cdcc5d0c5c39717,0xbc1d8c7638c2b05eb6,0x1f076298c02d98be18,0xb86e63188733e63086,0xe66230298c62df3aad,0xbab7a98ca18c81be9a,0x87e1ded3463c2530b0,0xc37077726b3e6251c9,0x4634063386e4c6616d,0x2d16ff352debf4d7cd,0x389fc98804dad2f28c,0xfacc6a26e6349c9686,0x58cfa3fe8bfc3a5b6f,0x5b8c6c3931acd45e62,0x30b8d4c6d0c690c5c2,0x223f55b31b88631e8e,0x388631c0718de75988,0xecaa6398b7af263906,0xc98ec73ccc750c7411,0x2108fda68c7c4a6178,0x63b9b7eb71acabd66,0x6727463d063c8b663c,0x67fead98f8728f718f,0x7c1463e862e8e3130,0xf0b62f0026385dd186,0x65187218fe7c153663,0x38b123acc4d16f8ff,0x6fcfc146299f65190,0x19cfd95aa3cc820c81,0x2df3d66420dffc1464,0x946438ee664302990a,0x81697546188d6b7afd,0x67f6e6271cfd95b44c,0xbf4b6dffd95b7e7eca,0xc891c2f313c4799107,0x831dc31a867c1cc540,0x30c8d0c8c0c8b39322,0xe68f5bd4c8f0c8e0c8,0xb479d1324da0cc3215,0xd733240db98aa23d5e,0xc31f82b8026507e25c,0x614255021e06fc6c10,0xc2d103244294828402,0xe863c063886368e2f9,0x649064806470642063,0x8c5639324ce8691eb6,0xeadff43464a9c99283,0xa8c800996171461982,0x64c0b664b864b05299,0xc9939b2a98a0726218,0x6c3268e4be80ecb450,0x8c9e0c9d11e64e0e32,0x8054c9f16f5d5bffb2,0x51865108f328477332,0xa2660772de8c3416e6,0xfa42d183144c731105,0x490df991e23f9315c2,0x47994a3b999480ab66,0x2399b19db5970bf95b,0x8ca73921e4329830c8,0xa10f6186c306431cad,0xc8b968e1422130e126,0x7965c68629cb4eedfb,0x8719523bacca839e7f,0x32b4266560e32ac32a,0x6ee2675930c8238b4a,0xf1564cae0c6560f7e6,0xc6571f0518a60dcca,0xc540cb11c4ccaf0cb0,0x2c867998cad19ff7e8,0xa4cca8bd932cce59f3,0xd20f868b3a5753154d,0x65a8632d0dbb3fcf32,0xe66fa43e0ae595738e,0xf243c8e2c68cb60db7,0xcae31b3f8ee2d247ac,0x5591b98]) (by decide+kernel)
def stopd9_13:=stops 40 [0xc1e5fc8e0d2ff82c7f,0x17f21417e26f20bf91,0xe3023f8c0b42fceeda,0x71fc9847f903f8988f,0xdd23da17e91ad0bf21,0xfd1342fcd342fc7342,0xb44c5ff0685f859b42,0x4d0bf40d0bf0f9685f,0x316e49a16ed0264bf8,0x1fda282fc4dda17ed2,0x38bf0f31fc3347f0b5,0x17e16638bf1ca8bf34,0x17e3b217e80717e393,0x70a2dc704c97f087]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 593 3255 [0x86ff56b99579271326,0x2f2e5902a0c51732ab,0x1e8655940eb8e25caa,0x99927730e64fa05581,0x73b383e620e6877d0f,0x62acd8b921f8230c8a,0x74a9a2b69a30ae2046,0x6701cd9b7ef21f3529,0x9c6f9d191864c32282,0x86e4ab2497bf337736,0x326559e4cedac84623,0x9e2dc39c15e489fd89,0x9a0073a63e48df5689,0xc8daa5ea9eb3c90fc0,0xaab3e133071b3e4ecf,0x449db723a6556c9936,0x24140f2a1e7c1f09bc,0xae4e887f06c5064704,0xe49299ceab8acfab74,0xbb745dcf99b80f7fc7,0xc6e0431ccce9be7ccd,0x21126e70df99b6ec8b,0xebccc4f7faab262a91,0x2e897638938d548c49,0x4499896f9d04a448c0,0xcc5cf350d849c667ca,0x8411e799ac26d76aa4,0x8db777d220013440e7,0x6d13480e7ce6e4b1e4,0xb7c0f24b6cf9db4c6d,0xd9c41c0ebcd52e79f3,0x4411cd20448324976c,0x8d8e0c943952bb4f24,0x4ab3ab52aea2888339,0xe3248494a53cc08919,0x603702b90e0e884b2c,0x4fecabfaa22f82210e,0xad3d3cb3a4d6c56b95,0x480dc153d3cdc03704,0xe6110a1324410e0e8c,0x8cb9b5b535cbb1de91,0x78c933754567991a83,0x10febeff81e4e45c9e,0xecae66c3a41c57613c,0x9daf5ddb9e44bbf919,0xbb9114bbf94dcb96ca,0x9da48edbbd79a4ce2b,0x7637e4ec64b1ccf948,0x72ebbf0810c53ee45d,0xb92a795de08ea4c171,0x3261d7b7311a7b9444,0xc494c77fa76fd7b69e,0x74a75958adf1c06e10,0x6a6d695d8bc21dc7f8,0xe3477f80dc11d8ff7f,0x1b82d69e2f58df9e7,0x6e1376e2179eb4eff,0x1e406e19456ddebcc8,0xb568130074c33fb73b,0xb201b8dbb3fc8a0371,0x13aec5e7a34f201a8b,0x2e0a7ecf988cf880d4,0x33a8ab4f76a9d09279,0x9d03180e9ca7abd7b7,0x4ab990a5d75234fd76,0xae62b87507257a262,0xe8110e110c0d900c9a,0x5d61f5c7579b5f4d11,0x89189689b8a08ba956,0x4a48281b090]) (by decide+kernel)
def stopd9_14:=stops 40 [0x9417f38717e26e38bf,0x5f9a0a92fc725e97e3,0x8818fe6840cbf24b34,0x297e6832cbf345165f,0x7e68b0cbf0c51fcd06,0x68984bf2631fc98cd1,0x222bcd222fcd16297e,0xa68bf345e65fa21fcd,0x79a2f72fcd17a97e49,0xe068bf0b3345fae345,0x8d17e683e4bf3498bf,0xa2fd01a2fcd04697f4,0x5fb0345f9a0992fe11,0x19e68bf1af345f9a14,0xd25f97e6be17e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_14:stopL9 stopd9_14:=stopg9 (stoph 482 3369 [0x275b8ddf2405414fbb,0x630a22eaa102a0e79f,0x409703a90b972d8f2d,0x68aed368d6a763271b,0x406e134f7279025c77,0x953d376a93b5d4b9e0,0x3aa1cc56f8f063cce8,0x469fce88bcb4b408b0,0x3caedc42f3cf84844b,0x2b207ee07ed19e7995,0xac87884bec26a0938c,0x87ae37b24ec709ac0e,0xf0a2009a820eb0209a,0xeee6461940c775a1e6,0x574025c2cac3c1810d,0xaa954a7be893c07c90,0x4c24480a207a6f8713,0x315d30c3c55009df24,0x798a35a77e9f1c3349,0x793bf1b52bf1c3ddf5,0xdf5793232800c9f4a6,0xad09567bbee3738e69,0xaa43acd6865104d403,0x71a0f5c9252af9713c,0xcfaaebeffc884bbf92,0x6b26213540eb8ebe71,0xab26dbfde5d8e7d51b,0x6c44b97a48d13be9e6,0x763b9ea792eb00f7fe,0x39015384f77593dc7,0x472f56b2ae3f32968c,0x9ef499e58c92af580e,0xcb1d20e1ea887acd45,0xf0f55ea55baf492ccd,0x78aa8ac8ad89087ad9,0x1c1c1b2804d4194872,0xeb54af46895807ba39,0x6c292312f1451491c3,0x4215c78792524130d0,0xf82eeb67c08631b3c0,0xb54b251c7efecf878b,0x68b3deb3c0423845c8,0x4cf87b2abd6b27175a,0x359554459f77438fd6,0x887f3dfd9ee4a61e4e,0xd33ddd6cf816c63010,0xf03dfc9eab226efe8e,0xd745cefcd9393cf58d,0xcf24c3f1dc45cc4ba,0x9385f0f27a48b3e035,0x624e20211fe3370767,0x9eabdc658e5dfcb029,0x9dcf9c7cf7f2b157ad,0xf9b20ab9f2f57c5844,0x4e32e49954b1cbc52c,0x237e4a6e4e4f7f7a4e,0x261fd6822d1d47b50a,0x722f27]) (by decide+kernel)
def stopd9_15:=stops 40 [0xbc0fe69417e26e68bf,0xfd705997e65a3f781f,0xbf1011fd7522fd7262,0xfa1c8feb8264bf5d08,0xc3fc7f5df0bf5c35e5,0xea1df50fe1723f9a1f,0x2cd517e89515e1063b,0xcaa2fd5262ff82a2fc,0x325fc2545fd2545f87,0x7eabe17e35ea8bf541,0x23a3f88ea22fcd0511,0x88bf1291fc4a5117e,0x2fe80ef407fa088b7a,0x3622]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_15:stopL9 stopd9_15:=stopg9 (stoph 553 3478 [0x32ae3b78b889385f0f,0x738ecabcbd61163127,0xc7e79901100ca6399b,0x65505751c13e96559,0x71ef0e470906cc0088,0xab3aae02bfba2564c,0xa6de3811016da754e9,0x397290220215d4704f,0x29924a52a15495494e,0x61338fca914e040c94,0x2733214b89970ed820,0xa86825622cb8762113,0x85761c1d9046e79c08,0xde8385003b09646530,0xa8550a773344cf98e3,0x658e03b061559c7e79,0x96093e2c46e4e6783b,0xdd27caa2f01d840927,0x3cdc4c995c71e2c918,0x7fbc9bead7076632af,0x179325cf5c78b2463b,0x2dcaace39312712e55,0x901800cae04dc38288,0x2bb814496559c7e79,0xd6b944ad18e367032c,0xd96f4acd3994060131,0x2e0ed009ac87851016,0xefeefab8e1eeefeeff,0x1701da9d6efe387bb9,0xc4b232b842bc026b02,0xcc71efc1c30196401c,0xa576aa5a77cba6a268,0xed801cc2559e79a4bb,0x6b243e0061c34135c0,0xe4df5cbfd17d4b051b,0xc826c021781db8ab29,0x2b663a46cf0c32d02b,0xb1537d6d15d7513481,0x21801dc094a5261d13,0x80068032d82bd026c8,0xbb6a26942570c7e636,0x1763a529782a77adc2,0x1c381b4404501970d7,0xaeee89a7095d07c139,0x8de1ec8bf9db24a775,0xc893738b9ba2fa0928,0x42156792c91a09289,0xc09489e893c65c97dc,0x4e04a45db7be24e355,0xa26d0b43b9399b94f1,0x8a1880e67250fdbb08,0xe50381276db22fe096,0x954844c471dd549f29,0x743b79a38b25cf5e85,0x3b83cd2471dd54b92e,0xcd9cf52e27bd4854e,0x49e13801441cc8c32f,0x3d07d806d3065f1d65,0xfb62aa94af4a89ab09,0x3232f18f1e497196bd,0xb980e47ab58f707781,0x3b1d4e2571e0390ef9,0x9bcfc9d4e403909c7d,0x493d5cc0301358742e,0x6187101c1de9d65cbd,0xfef39fb995adac90f8,0x57b1c1df0ab2936d,0x93e39222048da81866,0x92b9caf8689ac095e0,0x8bb924a52929a999aa,0x4d91]) (by decide+kernel)
def stopd9_16:=stops 40 [0xc845117fb077d888b7,0x98bf0b3445fa5da22f,0x17e88234bfa488bf44,0xfd104c97f09117e811,0x8d7a22fd10a2fd8222,0x2fcbf45f0bf0cf445f,0x1fd1282fc4dd117e89,0x5ff00b327c5d47f735,0xce317e482ccbf60166,0x917e5723f8598a2fc2,0x2ff8202ff804697fc2,0x8bfe0c0bf09f1ff864,0x47fe028bfe118bfe04,0x581fc5647f3c71fdb4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_16:stopL9 stopd9_16:=stopg9 (stoph 522 3565 [0x1e426b46fc86f784e,0xb7a7060705848d1be4,0x57c1c1df9cce0d1bfe,0xfc88906d500f206610,0xebcca26b4257c24fc6,0x383c3838246a8fae1,0x850384c38483844384,0x82ceb37e837ccc7bd3,0x55ecdce160e1509ee3,0x1713dc7061d66fd98f,0x1e7070043070118f83,0x843094ee73febc793e,0x63e6ce171cf61c7180,0x9f9c301c1e1c061bec,0x8e1939eb1b94893d4d,0x7dc77c07239cd9c343,0x70386c73d384038103,0x63dc70f070e84fc738,0x43834381431bf800d4,0xc2f385427c3c90a384,0x90a4fe6ec1d63ce1f1,0xcfce200e1809c40420,0x5c78f7633888c73884,0x5154e120e0631f766d,0x1207118ee7cbde73f2,0x3894c7cdf2afcf97a7,0xc9c4c63918e7e6ff0e,0xe290e280e2739763e7,0x581c563d71c5463cfc,0xcfcdff0df806fccd9c,0xe6ce2e1c7169c908c3,0x8bc70bc9e70987049c,0x1907188ab2ec738c03,0x71d954e140e0a397a7,0xee55649f2e17b05466,0x5b9cb4c0d326e64c5e,0x51cc9c681c667848da,0xc871c071b871b04ce3,0x333938d8e40862ee71,0x781c76301471d0664e,0x431b62f38dc38f471c,0xc6a3738fc73271f00,0x9c82399390031c7001,0x7251c6872cff33631b,0xa0dcf9e3310caa71c8,0x7d1d444603320ee488,0x970f0039087bb57fae,0xce441c721074e4335,0x77337266e7d64f6fd7,0x8e7a4e19c8c1b53914,0x92839243920eb26723,0xce4c1dce3392c02603,0x381988393455c1e084,0xf00e240cca13393c39,0x8a3b4bed11ec111a0e,0x63944e672802fe0f9,0x2a8724072a07298729,0xa099cb01cae1cac727,0xe5c0e5b0e5a0e590e4,0x365539641b9c6c6b0c,0x370e5d17caf7d1b5cf,0xf86e672d04ce5e3ace,0xac33980773d6042872,0xc22bf3cce5b06e71c1,0x328e6327f98e62099c,0x2a63970c671c8aef7a,0x96b83c205fcf371cc8,0x328a9114383c305fc9,0x72402fbb8ebdd51747,0xc65517edcdcce6619e,0xae8e488f0dcd5f199,0x57e8aa22401c5019a0,0x399c7a71d6d5ea9faa,0x6670e6804db150f10,0x38a833484ce6a0e69,0xbcd56f447c044883bd,0xc28f889c548e52874,0xb431cd87339ac385cd,0x39c439c039bc39b839,0x3a84ce740e730e7239,0x73c873c073b873b07,0x73d]) (by decide+kernel)
def stopd9_17:=stops 40 [0x1f2989f1b11fcf247f,0x262fc235317f49317e,0x262fe12627f2262fd0,0x262fe3262fc9262fd8,0xe111fc49c7e1671f85,0x1f25fb00f92fccbc7f,0xfc3e4517e1f318bf24,0x47f2b71ff84c7f2c71,0xd2fe9282fe7522fc51,0x591fdd64234bfe1508,0x4bf1071fc41c234bf7,0xfcce47f0ad1fc2b423,0x6a82ff85c234bf3cb1,0x7ee9280bf4014a5f84,0x100bb9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_17:stopL9 stopd9_17:=stopg9 (stoph 510 965 [0x8ea1b6b2639ec13702,0x2a447826e842fe5cc9,0x1818ec17e816c81cf8,0x86b40e5bb3cdd279a,0x839f4c79ce04dc5e6f,0xe324ce351c2f37339f,0x39a9d041d021d001cf,0x29b8dce7509f332a73,0x99d0838e9d0609bc6d,0xe861c4d53a1436dfac,0xce76099ce01d0e2af4,0x3a28e4e89099d103a6,0x3f06262f64e8b1c4d5,0x686690656863b84dc7,0x70c06f106d706bb068,0x787470746874607448,0x8372d94e7caa73b874,0x51cf01d181cfe6a5fa,0x780bf60b660e900da1,0x99d24759d0038e910c,0x9e454e9339d0a8e8d0,0xe0e81352fdc2d9ceb3,0xee673d063a50d8a8e8,0xc0f72da03a582674a8,0xb27479d6741068705f,0xbc61aee19a638c7909,0xc9d341d321d301d2e1,0xf206bc066a0e31e826,0x274f074e874e074d86,0xcc9bb1d927ce234e33,0xc3a803a7c5bb8c7c0d,0x73f9ce23474d9773a5,0x6b9e663a703a60645e,0x20c7d0ea10ce3a7ce1,0x3a90c468e800ea30ea,0xcea74e874c87529b6e,0x9cfae3a9831d026235,0xe7501ce33a783a683a,0xaa4e4ea81c6e67410a,0x1c863dcee6e3766553,0xb1dccc7593aa871d06,0xf33ab064c37559e4ea,0x2700361e48caa7569c,0x3263a1039103b31d5a,0x879432af33abc71d5c,0xfcbd23e4224813845b,0x44e203cb0eb10eb01e,0x83ad43ad03acc3ac81,0x654eb70dcceb0393ad,0x67cde8c75898faade6,0x8db59ccc9d3ae43ae0,0x2506737a3ae87079c5,0x7967366f4ad8ebb392,0x87a0079e6d54ce6dbf,0x3edfef3f4ebc04e521,0xa64ebd03d11db7fbcb,0x29e4a09c912a199f59,0x3af8e7acd38a2209d0,0xcc75f94f67e759a559,0x62187a607a41d80399,0x82079c33fddbf3f44e,0xea81ea076187610c9d,0x42bf02740273821b81,0xa223c94239225836d5,0xec40d7c1db55144613,0x736d54a9d8c23cec50,0xc1c8a23ce1a3935f46,0xe3b2064c7639b551d0,0x3a45b87ac32af27648,0x13a80f5cc7c9bead1,0x71af87391d3d679225,0x9b39d942ace4758d9f,0xc70ebf153b2ce59fe4,0xba8ecd0ecc0eca31ce,0x8f47a3b3c3b382000d,0x17583b440f6c267681,0xd436ea3b443b4c3b48,0xed605d619cd68ed50e,0]) (by decide+kernel)
def stopd9_18:=stops 40 [0x1965fa02512fc5dc7f,0x65f8788fe1e280bf40,0xfa03d32fc24c7f4012,0x9f8fe27e80bf406865,0x17e80b24bf406725f8,0xc2405da0e192fdd350,0xa0145f924057b0405f,0x1f0bf0cf405fa01457,0x3471fc51c7f40a0bf4,0xf1590af2131fc6147f,0x7f0951fccf47fc9f0b,0x71bc694772311dc8c4,0x108bf08f1bc23c7f4b,0x8518bf2508bf6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_18:stopL9 stopd9_18:=stopg9 (stoph 499 1494 [0xe6049076b8e7f2bdf2,0xfe6012459502486fe6,0x7a2f9a2018fc12860,0x3df3b6c3b683b643b6,0xdc0ed61bfbf54f4921,0xe3180e41a9e38edd0e,0x7e68b100b0f0edf0ed,0xdc21dc01db81da40ff,0x1cc71dbe1dbc1dc41,0xe2e327720771803b0e,0xfb9288112e0f8a1d8,0x37335f801d82890275,0xa69f8a71dca0dd5679,0x82c402c3c3b743b4c3,0xa464ee81fca3b9c3b9,0x31df2c402c3c3ba83b,0x9f7a55901cce4dcc07,0x7c607182b44e8a676,0x800a2509d509450898,0xe1b0d460d450d110c,0x37dc77ce880e470e1c,0xb9c3b9873d3bb03bac,0xeee0c8137f9dda1b93,0x7a7dab7f98eed0eef0,0x4106dac9de00f8e18e,0x5593bc8e4df5c77886,0x1481dea6ff3bd03bcc,0xe2fcd81841b93bd830,0xf21df03d3bdc3bd8df,0x73bf05499df61df41d,0x41906636fea9dfa13c,0xefe0efc09e39d121a2,0x521bfcf010f000eff0,0xbc41cd4fad6ffe4c0,0x500c239eb321031db0,0xc998f030f020efe008,0x3ccc6898773677a9bf,0x20bc61cb4fa513363f,0x7f9dee738cd140e9db,0xc73e4f050f040eff2,0xef499e101e001e0e1e,0x639e16133c283c24df,0x3bf427bfcef21e9e18,0xef9e1a39f1ae4f0115,0x3c179e1c5d97f1f9e7,0x2fe3fbf522f855993c,0xdfbb8e68b1c990a7bf,0xa2631ec9e2238f103,0x7215c7e3f3cf1c072,0x898cbe358e78918fe4,0xdfe4a2719e7153df47,0xc871df54f1419f8fcd,0xf150e8b0e4b31cd170,0x6dac98f160e1a7ba8,0x93c60e4df5c78b868c,0xe0a7b6a7f98f103955,0x17553c64e76e68c874,0x9e678c078a8789078d,0xf1c19e4f1b0dcdc4d,0xe401364f1f0f1e0f1d,0x481e461e4418f21399,0x9387931c9e4a1b021e,0x9ae196219123279407,0xe1bcc1b681b041a361,0xe581e561e541e521c3,0xcb8f2d0d1c0c8a0cc9,0xd830f2f0c79704d927,0x6d4361026cf33880e4,0x64584f1d93884379c3,0x4cf301c6c08c9a3a72,0x6145b9a3c1918326e6,0x83cc4388837a036d83,0x60f35193cd03ccc3cc,0xd079c84cf380f370f3,0x6598646879e079d879,0xf290f1c2ee68f866c0,0x322f3cc4e4e8c006a0,0x7c1e7a191c1e541e3a,0x7e327991cf331d1a1e,0x8bcf41099e801dfc1e,0x9e8800d41e861e846d,0xc78db645e7a280610c,0xf33393a3801a83cac3,0]) (by decide+kernel)
def stopd9_19:=stops 40 [0x9413e19f089f8428bf,0x5f920992fd804c97f0,0x91b8fe28264bf8c132,0xfe3923f8fa8fedd23f,0x3fb0505f89bb02fc50,0x5047f0d31fef0fe2a2,0xdd3c7f1491fc9282bc,0xb828a2fcb2c7f1ed1f,0x18a2fc8bc7f22f145f,0xf70ffb8517e1c63f87,0x44517fc3628bf1e11f,0x5fce145789b8a2fdd,0xf8ffc3a3f8a50578a5,0x1c4237f0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_19:stopL9 stopd9_19:=stopg9 (stoph 595 3910 [0x2e6a28a391531648c9,0xa8f323325262523cf3,0x57537af68c4c85ec94,0x7caa61b0cb8e380844,0xca3a4cc0428cabaed2,0x5dd549f2c810a75a6b,0x2ea4bd273ff51bb2af,0xcd42deccaa462773ce,0x7acfeb14d7f4d0dac0,0x5646e62e79b243358e,0x1b43eb19548dcc99e5,0xe7add7d5476336027c,0xd832af327133cedd9f,0x2667c0a43689f23587,0xf68ccffe712a70dd63,0xe66fa44c8b418216e1,0x79b3cabc81504ff363,0xda1383ee2c6e67feaf,0x8403f11566d8f1f90c,0x12c063986d8066f05,0xc15dfb1feb95f6d14d,0x3c03f303f2092c907d,0x8670058504fd04fc04,0x9ef096131fbf8db21,0x495529fc688a690a28,0xfdff66ad9e8df9d7e9,0x8946ad213495525758,0x1446265c662a6261d1,0x1867103f419571f9d6,0x484f804b118f9f8db4,0xa2aa295d7e94535051,0xc864c336827f01fa86,0x54f7c7fce9dfcd1d19,0xcd20428a22ab26b521,0xbb4d7e9427f81fb18f,0x428a63f49d2356c56,0x30ce81383f939c79fe,0xb0e07f4595bace3f32,0xc096331f98db80cea0,0x93b6f9ed1537fd68a6,0xd6466eab262c7e736c,0x14080fec2643f931fa,0x57ad9c7e646fd2b99b,0x75d698d63f3daebf4a,0xc8ce80a0607f82d899,0xbe3f30308277ed5364,0x303085b1fbe3f3559f,0x9de79a489d051bac37,0x4b18e913c73cc53322,0xcadb9b2433b84e100,0xfd176eafe68946080f,0x13e12b88046614299e,0x9e0649c46c7cf19be9,0xc8128e11360a36f061,0x4f9d14dc145413e812,0xae2d23cf88995679e6,0xe080612ddbf70a648a,0x5237dc7cfe91400a0,0x84021f820209648401,0x89c06df0c33c82c482,0xf0a2b09f5096509480,0x5fac76e6b9a4b810a6,0x5a15be518b82095266,0x4b0d2c5517545f530d,0x890546f51e14925289,0x70509040512dfb58be,0xfcefb4e2e043ac9867,0xb9254ab3ccf1a4969e,0x733bcaa2cfffac9851,0x74cfd02a017f241d09,0x20304f99ffcf9dbcc,0xa2e0c494e04ff3a285,0x8459f3739fe9992b7f,0x9e73ff1e65a667fa84,0x582038c1c7264225a2,0x3355b15af0545c2028,0xae64d9e489f3733163,0xf993676fd7cd92e607,49]) (by decide+kernel)
def stopd9_20:=stops 34 [0xfc86c7f1691bc5a47f,0xc7f1a71fc55c7f09d1,0x651ff88c7f2a71fc77,0xf8947f18f1fc8647f2,0x7f7431ff89c7f3d11f,0xa60fd307f7371fc8a4,0x7f2ab1fc3247f1831f,0xc5e47f24f1fcf0f678,0x7f17b1fc4d47f4ad1f,0xd1fd2e47fe291fc854,0x73]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_20:stopL9 stopd9_20:=stopg9 (stoph 551 3464 [0x3925bb3cc99f223899,0xc3e4864e260dea0db9,0x20579933e543e503e4,0xe39228464c33d0e10,0x317aa81288a3067c05,0x8a88101f2c33c9dc09,0x878206020587cc07cb,0x8a400860c33e828802,0xf9b0f9a202a3e64e4,0x50bcf9e0f9d08f9c,0xb1a1b182f34bd53ff5,0x71e941e081c521c501,0x9c816c1f4018f9f15,0x5b0a9867e040d05e7d,0x50d8e1fea77245280,0x19e81444103817d3cf,0xe578a74074a8cfe326,0x40f0f08393c18262f,0xbd3fb5759e48a10512,0x2a7a5863c1817b802b,0x1c914e3261a0470824,0xba53ddfca22a0e6341,0x5fceee7593e8875d7a,0x240dc5fc9f4818fa30,0xaee28a820987d28a88,0xa7393640e67d3067e2,0xb0d9139ae74fbd0bcf,0xa8d020a2c08280dce2,0x33bf15772634187d40,0x8179c581b24133ea47,0x20a87859ccfaa393c2,0x11521f562a453828b8,0x14d9039ae54fb511f6,0x81f5a18f0a05e7d60e,0x6e64cce6799e341e1,0x6ca06e7a93649f27d7,0x2e0d95099f601f5e72,0x587324ddc9b281364e,0x3659e45e6773db9336,0x89ed44d917f2a9b99,0x8cc9c601c5e2b8ac8e,0xe105857926e3ec43d6,0x8320bd9e79cbe3420,0x63f238d92f8d0c0a34,0x45e89e94b7d3eb58cd,0xa07d98a9f641f121d6,0xc6685f8fc9f6a4be7d,0xeec793ce96ea97df4a,0xb71f3a64f8a0eb331,0x3ad0c7b91e4f2a5b68,0xfb80fb71510583ed8,0x8e3833c687051b041a,0xf761f743e347dc98fc,0xd42fc73ef4e799f781,0x8db8f277d1e14b653d,0xf7e63cfbe1571d6a5a,0x74571e34402fc7e7c9,0x1f1e75b07753b1f91c,0x207e0028e0a88360bf,0xc71c781a24267e0834,0xe18e17df1a3f08262f,0x3c9db4b5d3db47e207,0x67275b84f9e6778f66,0x307e2828e8a88381f1,0xc7318a17e3f238f87e,0x13b28fca0fc90fc80f,0x531f18133f303f2cb1,0x41d05fc9f9c38fcd1,0xc3458e108056bc451e,0x4d6f6510760d1833cc,0x6906f76ac4ee75d2d1,0x68c9fa01f9e38f8d0f,0xf331fa20bcd972ee34,0xfa46daa21003717f2c,0xe8abb8d1c0a4208421,0xf4f3d0bf96799fa619,0x71888e292352274d2c,0x58291021107a607190,0xe7a2898d1e1fa82a34,0x1337317d389d147ea8,0x4608461f1c1ed41dfa,0xf5c39e8db5931fac0a,0x7e7993c7733c985ee3,0xd13c7ebe79e326c93c,0xf2e3f60a1133346272,9]) (by decide+kernel)
def stop_d_9:=((((stopd9_0 ++ stopd9_1) ++ (stopd9_2 ++ (stopd9_3 ++ stopd9_4))) ++ ((stopd9_5 ++ stopd9_6) ++ (stopd9_7 ++ (stopd9_8 ++ stopd9_9)))) ++ (((stopd9_10 ++ stopd9_11) ++ (stopd9_12 ++ (stopd9_13 ++ stopd9_14))) ++ ((stopd9_15 ++ (stopd9_16 ++ stopd9_17)) ++ (stopd9_18 ++ (stopd9_19 ++ stopd9_20)))))
theorem stop_l_9:stopL9 stop_d_9:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl9_0 stopl9_1) (LevelN_append stopl9_2 (LevelN_append stopl9_3 stopl9_4))) (LevelN_append (LevelN_append stopl9_5 stopl9_6) (LevelN_append stopl9_7 (LevelN_append stopl9_8 stopl9_9)))) (LevelN_append (LevelN_append (LevelN_append stopl9_10 stopl9_11) (LevelN_append stopl9_12 (LevelN_append stopl9_13 stopl9_14))) (LevelN_append (LevelN_append stopl9_15 (LevelN_append stopl9_16 stopl9_17)) (LevelN_append stopl9_18 (LevelN_append stopl9_19 stopl9_20)))))
def stop_x_9:=toC16 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:834=stop_d_9.length:=by decide+kernel
abbrev stopL10:=LevelN true stop_T 10
theorem stopg10 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 9 354 354 834 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_9 Wp hs=true):stopL10 Wp:=levelStep_fast (nl:=834) (nx:=stop_x_9) hs stop_cfg stop_l_9 stop_n_9 rfl h
def stopd10_0:=stops 40 [0xf643f901fff0fe007f,0xe2de3fe21fe00fe187,0xf1fc40fe1aa3f85d8f,0xe1463fac1fc2247f14,0xfe087fb83fb81fdd0f,0xfed07f903f8c1fc20,0x10fea87f5c3f9a1fc7,0x91fd30ffc07f0b31fd,0x7f403f8468ff487f0f,0xfec07f0991fe10ff90,0x90]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl10_0:stopL10 stopd10_0:=stopg10 (stoph 1134 354 [0x8e94a53cc932f4b249,0x94cbd2522562917a53,0xa5294a5294a5294a52,0x9252e43e89bc524594,0xc9488c98a5294e3a79,0xe4ca71d294f34bbc9c,0x294a52977a6ac6b445,0x24ab14962c925294a5,0x294a577a249c8963f3,0x81124909444c9294a5,0x42f4a71d294a799329,0x4b0949e30e242510b4,0x925294a5294a49a529,0xa52515163f3268692c,0xcb1c99da24f34a5294,0x52cfd318f489694c8b,0xa4c5cdfc5924a5294a,0x51b9e391b89889a794,0xe4992275e2925e926d,0x7467c493a34e85e9c7,0x25924a529e4b9b289a,0x58e494a529c7e64d75,0x3eff78924b7a249f14,0xa4a45e96493c493cc9,0x11f312928bea3f68fe,0x94a529c7571971bb1f,0x4be3458ec925294a52,0x9a60ca24e397324a79,0x7513947152434c8bf,0x31652594a5294f3be3,0x4a538e54d25d44a3cd,0x8712c7e644d2c92529,0xa524c94aa65294a529,0xcd29992922f24a5294,0x9493258685ece39325,0xc7e644d2c925294a52,0x24d0d25294a529f912,0xa4ce94ca5be988a24b,0x68aba2ea8cca366a92,0x78bf893b91d51f1123,0x6885e94e3a5294f34a,0xd39294a5294a53c1a8,0x4a53cd1c6b6a4b24bf,0x7f4afd36942f2269c7,0x6bd1cd47c520b49955,0x3ae244512d45251734,0x2679925294a52b234e,0x93fa5b2986a6a69c1a,0xa28e8b1a31a927aba6,0x8e9991c11f1121a895,0x94a4846eca5d1645e5,0x3a6029cead25294a52,0xbb44d5d329e69dd195,0x38f7891f44ed1595c9,0x63126494948f37428e,0x48bd94e3925c27e249,0x1227823cd2c9403462,0xecd3e1442f4e3f2927,0x5cd56a32dd4cdd36d4,0x47d14f45ad1895c9eb,0x294a52622f636a3ee2,0x963963144e24cf34a5,0x354bf53574e8029917,0x6a51c9479520b4b356,0x3aa245d13f45bd18b4,0x964a26a4a5294a5242,0x1f4de53b14fdd42344,0x4a3d2af4b352ef4efb,0x9146b51cb58e8b5271,0x93cc9243d113945851,0x3ba2455245e94a56c4,0x5c258e822c232637a,0x29d18d125294a5294b,0xb961a997ad169afa77,0x9d1d747cd1329c7562,0x1291e7945c4f517f46,0x9671c5ec9279a52933,0xda90a991797324ead4,0xa2b5aa7029eda82aa2,0x68f9a41e969ae597a6,0x71202891a2b28cda38,0x63a59288e9c94a5298,0x493da294f34ed14535,0x4b3442f264d45fc604,0x4d7537f5b9d3af5025,0x5f58eb053014c8d343,0x61d1c947c522148f52,0x94978c18c28eb892f4,0x63f32262f649294a52,0x8cb8eb8fb892b453d1,0x9974dd4494908a78b7,0xad4bad34d4e1d137b2,0x24051594e36685e4aa,0x1d3cc9294a542b2342,0x667da2c7e69264c8bf,0x2536b4e95137eea47a,0x5345d519d473d2cb4c,0x22ea32e37a3fe24751,0x7e644c5e965294a529,0x431e3ae24dd38c7a2c,0x38eea58a9e6a8ea4a7,0x4bbd30b4cb574b44cf,0xf8f18a530a51a89acf,0x17963938a38b88cd8d,0x15a4b2517d193d4513,0x17a71f9227cd27b525,0xfb4a92aa67aa22a9da,0xd4aa5135d6b96928dc,0x47e2be3123f63da527,0x71452554cf544553b4,0xca7b69f9aeea892c94,0xcd135eab1da9a7369d,0xd482d125290512874a,0xf8911456517546ad1c,0x2f4928927992a8ba8c,0x892ce3a5294e3f8f44,0x2aa5aaea9917f32f4a,0xde5ae611af4ea67aa1,0x3225f51f14add2e344,0xa3ae8fba269652f23,0xcb1f9123689ea3068d,0x4a5256249c72e697f1,0x4a882a93ab2689b22f,0x6e8f6a41a9b4a746a0,0xe1121e898a2a68cca3,0xea7aaa5aab8ab32929,0xcbab44cf38e6bbca93,0x2bf4b7d3074ccd34f5,0xed12be8fca4a4749e5,0xa14512931a31c31d71,0xabeab4a938ec8bc9c3,0x1f9c7f46956a80aa72,0xa5d6989a67e99276ab,0xa4e6a446929a50a965,0x499278cf8d78e78f18,0x2f260e849c]) (by decide+kernel)
def stopd10_1:=stops 10 [0x3c7f1af1fc50ff187f,0xf89b8fe97e3ffc1fc3,0x25e8fea07f9c3]
set_option maxHeartbeats 0 in
theorem stopl10_1:stopL10 stopd10_1:=stopg10 (stoph 233 1133 [0xd5322fc72eb6892cf3,0x5d52ed511552558d56,0x297ca6429a6ae723d7,0x647b44eda4c2949a5b,0x511d188c4bc6a46e47,0x44e645285d24ffa4b2,0x5b567d5c7442f2e78e,0xf5d3d952854cd548d5,0x2d3334d7d37f4e8d72,0xd348952734a952eb4c,0x8e58f58ff8919462d1,0x39a8a08ad8b58b68dd,0xa8baa32ab9a49b294e,0x5ad3375d1271c91a2a,0xe85e4af2f9d7334dd5,0xf252b9336b9a854656,0x4b3cf1d2ae30224d22,0xabea66f4a179639132,0x954b1d3c74fe5139de,0xc6893945b518d46ad2,0x5e8dccb1c5e4d2cbf8,0x9491d27144d927ab93,0xcc89fac7362927f521,0xab0e99be685e622b63,0x963685f8fccad44e7c,0x3ae53da54a89ad744,0x62f3d101e44f68a71d,0x82d7349324b22fc72e,0xc1d523d4c5544559f5,0xdd2654a352b74ba563,0xf28fd8959472d21948,0xa28a38b48b98c48d88,0x10eae548ac7e644d2c]) (by decide+kernel)
def stop_d_10:=(stopd10_0 ++ stopd10_1)
theorem stop_l_10:stopL10 stop_d_10:=(LevelN_append stopl10_0 stopl10_1)
def stop_x_10:=toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:50=stop_d_10.length:=by decide+kernel
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=50) (nx:=stop_x_10) (stoph 27 354 [0x94a5294a5293b68929,0x9294a5294a5294a52]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 9478814428991271680
def wit : Circuit := ⟨[⟨.and,[1,3]⟩,⟨.and,[0,4]⟩,⟨.or,[7,5]⟩,⟨.and,[8,2]⟩,⟨.and,[8,1]⟩,⟨.or,[6,9]⟩,⟨.not,[10]⟩,⟨.and,[9,10]⟩,⟨.or,[4,3]⟩,⟨.not,[11]⟩,⟨.and,[14,15]⟩,⟨.or,[12,0]⟩,⟨.or,[13,16]⟩,⟨.and,[18,17]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 16) (p1 := 50) (p2 := 51) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127856__k14

theorem PEqualNP.Outside.V_meta_127856__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9478814428991271680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9478814428991271680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127856__k14.upper, PEqualNP.Outside.V_meta_127856__k14.lower⟩
