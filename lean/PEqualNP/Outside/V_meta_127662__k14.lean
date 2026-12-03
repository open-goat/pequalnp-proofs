import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127662__k14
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
def canon (d x:Nat):Nat:=let dx:=Nat.xor d x;bif Nat.blt dx x then dx else x
def u1' (m:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x m then true else u1' m xs
theorem u1'_mem {m:Nat} {P:LN} (h:u1' m P=true):m ∈ P:=by induction P with | nil=>cases h | cons x xs ih=>unfold u1' at h;cases e:Nat.beq x m<;>rw [e] at h;exact .tail _ (ih h);exact (be e)▸.head _
def u1 (d:Nat) (P:LN) (m:Nat):B:=u1' (canon d m) P
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B):u0->B
 | (d,cL,cp,P)=>
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
   if u&& !(ca||u1 d P ma) then false else
   let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
   if v&& !(cb||u1 d P mb) then false else
   let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if cz||u1 d P mz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else (u||ca||u1 d P ma)&&(v||cb||u1 d P mb)&&Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,bo] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | h
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · have hm:=u1'_mem h;unfold canon at hm;dsimp only at hm;cases hb:Nat.blt (Nat.xor d (Nat.land w d)) (Nat.land w d)<;>simp only [hb,bcf,bct] at hm
    · exact hP' _ hm
    · have e:=hP' _ hm;rw [show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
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
     obtain ⟨⟨a',b'⟩,lt⟩:=h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=by cases u <;> first | (simpa only [bfo,u3] using a') | exact hka rfl
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=by cases v <;> first | (simpa only [bfo,u3] using b') | exact hkb rfl
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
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
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,(r7 u (r8 s.1 s.2.2.1) c.2).map (canon s.1))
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
 have b2':t0 f bk ((r7 true (r8 (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1) q.2).map (canon (Z.getD q.1 (0,0,[],false)).1)):=fun v hv=>by
  obtain ⟨x,hx,rfl⟩:=mm.mp hv;unfold canon;dsimp only;cases hb:Nat.blt (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x) x<;>simp only [bcf,bct]
  · exact b2 x hx
  · rw [show r9 f (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x)=f6 (r9 f x) from funext fun r=>by have hd:=dm r;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]];exact h1 (b2 x hx)
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2',lo⟩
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
theorem aa9_in {l:L t} {b:L t} {x:t} (hb:b ∈ toC16 l) (hx:x ∈ b):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 rcases gm hb hx with hm | hm;cases hm;exact hm
def toC256 (l:L t):L (L (L t)):=toC16 (toC16 l)
def aa82 (cs:L (L (L t))) (i:Nat):Option t:=match aa8 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa92 {l:L t} {i:Nat} {x:t} (h:aa82 (toC256 l) i=some x):x ∈ l:=by
 unfold aa82 toC256 at h;cases hb:aa8 (toC16 (toC16 l)) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;exact aa9_in (aa9 hb) (p6 h)
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,_,n1,nl,_,ps,nx):=c
 bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa82 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):ST->Option ST
 | (ct0,ct1,ct2,ct3,rest)=>
  if k7o c.2.1 pq a b z u v ct0 then some (ct0,ct1,ct2,ct3,rest)
  else match rest with
   | []=>none
   | 0::tl=>if k7o c.2.1 pq a b z u v ct1 then some (ct1,ct0,ct2,ct3,tl) else none
   | 1::tl=>if k7o c.2.1 pq a b z u v ct2 then some (ct2,ct0,ct1,ct3,tl) else none
   | 2::tl=>if k7o c.2.1 pq a b z u v ct3 then some (ct3,ct0,ct1,ct2,tl) else none
   | h::tl=>
    let i:=Nat.sub h 3
    if Nat.blt i c.2.2.1 then
     match aa8 c.2.2.2.2.2.1 i with
     | some ct=>if k7b_2 c.2.1 pq a b z u v ct then some (some ct,ct0,ct1,ct2,tl) else none
     | none=>none
    else if ab0nx c pq a b z u v i then some (ct0,ct1,ct2,ct3,tl) else none
def ab2 (c:q0) (rl:Nat) (pq:LN) (a b z:Nat) (u v:B) (m:Nat):Option ST->Option ST
 | none=>none
 | some st=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some st
  else ab2s c pq a b z u v st
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (pq:LN) (st:ST):Option ST:=
 let m:=Nat.lor kR kz
 ab2 c rl pq a b z false false m (ab2 c rl pq a b z false true (Nat.lor m kb) (ab2 c rl pq a b z true false (Nat.lor m ka) (ab2 c rl pq a b z true true (Nat.lor m (Nat.lor ka kb)) (some st))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (pq:LN):Option ST->Option ST
 | none=>none
 | some st=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some st else ab3 c rl a b z ka kb kR kz pq st
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q:LN) (st:ST):Option ST:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y;let pq:=p++q
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) pq (some st)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) pq h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) pq h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) pq h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | y::bs,_::q,_::sfs,pk,st=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q st with | none=>none | some st'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) st'
 | _,_,_,_,st=>some st
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | x::as,_::q,_::sfs,pk,st=>
  match ab5 c rl s x p as q sfs pk st with | none=>none | some st'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) st'
 | _,_,_,_,st=>some st
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | some (_,_,_,_,hs')=>some hs' | none=>none
def k7b_0l (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c i0 i1 i2 i3 T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0l c i0 i1 i2 i3 T bm pn rm P Q ss hs'
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN) (Ws:L LN) (hs:LN):B:=
 let cs:=c.2.2.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC256 nx)
def u9o (R:LN) (T:Nat):Option u0->Prop | none=>True | some ct=>u9 R T ct
def stOk (R:LN) (T:Nat) (st:ST):Prop:=u9o R T st.1/\u9o R T st.2.1/\u9o R T st.2.2.1/\u9o R T st.2.2.2.1
theorem k7o_ok {R T ct k r a b o u v} (hc:u9o R T ct) (h:k7o k r a b (n0 o a b) u v ct=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 cases ct with | none=>cases h | some c=>exact v0 (R:=R) hc h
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
theorem ab2x {c rl pq a b z u v m o r} (h:ab2 c rl pq a b z u v m o=some r):∃ st,o=some st/\ab2 c rl pq a b z u v m (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz pq o r} (h:k7b_1 c rl s a b z ka kb kR kz pq o=some r):∃ st,o=some st/\k7b_1 c rl s a b z ka kb kR kz pq (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0nx {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0nx q1 at h;dsimp only at h
 cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
 · rw [e2,bcf] at h
   cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
   | none=>rw [hp1] at h;cases h
   | some l=>cases hn1:aa82 (toC256 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1,hn1] at h;cases h
     | some sn=>
      rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
      have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
      have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
      rw [<-p2];apply x7 l sy
      have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
       have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
       exact hg _ (p2 ..▸nk)
      exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
 · rw [e2,bct] at h;cases h
theorem ab2s_pres {R T t k nx pq a b z u v st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b z u v st=some st'):stOk R T st':=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · cases h;exact ⟨h0,h1,h2,h3⟩
 · split at h
   · cases h
   · split at h <;> first | (cases h;exact ⟨h1,h0,h2,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h2,h0,h1,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h3,h0,h1,h2⟩) | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | (cases h;exact ⟨(ht rfl).1 ct (aa9 hg),h0,h1,h2⟩) | cases h
     · split at h <;> first | (cases h;exact ⟨h0,h1,h2,h3⟩) | cases h
theorem ab2s_ok {R T t k nx pq a b o u v st st'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v st=some st'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · exact k7o_ok h0 ‹_›
 · split at h
   · cases h
   · split at h <;> first | exact k7o_ok h1 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h2 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h3 ‹_› | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | exact v0 ((ht rfl).1 ct (aa9 hg)) ‹_› | cases h
     · split at h <;> first | exact ad0nx ht hn nk ‹_› | cases h
theorem ab2_pres {R T t k nx rl pq a b z u v m st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2 (q1 t k nx) rl pq a b z u v m (some st)=some st'):stOk R T st':=by
 unfold ab2 at h;dsimp only at h;split at h
 · cases h;exact hs
 · exact ab2s_pres ht hs h
theorem k7b1_pres {R T t k nx rl s a b z ka kb kR kz pq st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:k7b_1 (q1 t k nx) rl s a b z ka kb kR kz pq (some st)=some st'):stOk R T st':=by
 unfold k7b_1 at h;dsimp only at h;split at h
 · cases h;exact hs
 · unfold ab3 at h;obtain ⟨_,g3,c4⟩:=ab2x h;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
   exact ab2_pres ht (ab2_pres ht (ab2_pres ht (ab2_pres ht hs c1) c2) c3) c4
theorem ab4_pres {R T t k nx rl s x y kR p q st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab4 (q1 t k nx) rl s x y kR p q st=some st'):stOk R T st':=by
 unfold ab4 at h;obtain ⟨_,g3,r4⟩:=ab4x h;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 exact k7b1_pres ht (k7b1_pres ht (k7b1_pres ht (k7b1_pres ht hs r1) r2) r3) r4
theorem ad2 {R T t k nx s x y kR o u v p q st ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hst:stOk R T st) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q st=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m st' st'' ex},stOk R T st'->ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl pq a b z u v m (some st')=some st''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m st' st'' ex hs' hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    exact ab2s_ok ht hn nk hs' br
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {st1 st2},stOk R T st1->uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) pq (some st1)=some st2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz st1 st2 hs1 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp ((p0_eq ..).symm.trans hs');exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨s3,g3,c4⟩:=ab2x h4;obtain ⟨s2,g2,c3⟩:=ab2x g3;obtain ⟨s1,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
  have hs1':=ab2_pres ht hs1 c1;have hs2':=ab2_pres ht hs1' c2;have hs3':=ab2_pres ht hs2' c3
  cases u<;>cases v
  · exact cbr hs3' (ac4 hkR kz) (ep false false) c4
  · exact cbr hs2' (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr hs1' (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr hs1 (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨s3,g3,r4⟩:=ab4x hpk;obtain ⟨s2,g2,r3⟩:=ab4x g3;obtain ⟨s1,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 have hr1:=k7b1_pres ht hst r1;have hr2:=k7b1_pres ht hr1 r2;have hr3:=k7b1_pres ht hr2 r3
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) hst (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) hr1 (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) hr2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) hr3 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {R T t k nx} {rl:Nat} {s P Q:LN} {x:N4} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 (q1 t k nx) rl s x p ws ww (ab1 ws) pk st=some ho->stOk R T ho/\∀ w ∈ ws,ac9 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ hst _ _ _ hgo;unfold ab5 at hgo;cases hgo;exact ⟨hst,fun _ hw=>(by cases hw)⟩
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases pe:ab4 (q1 t k nx) rl s x hd (Nat.lor pk sf) p q st with | none=>rw [pe] at hgo;cases hgo | some st'=>
     rw [pe] at hgo;dsimp only at hgo
     have hst':=ab4_pres ht hst pe
     obtain ⟨hho,ihw⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo)
     refine ⟨hho,fun w hw=>?_⟩
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,st,st',hst,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st1,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=ihw w hw
       exact ⟨a,b,k',h1,h2,hh1,p'.trans (by rw [mp];exact perm_middle.symm),k'',e'⟩
theorem ad4 {R T t k nx} {rl:Nat} {s P Q:LN} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 (q1 t k nx) rl s p ws ww (ab1 ws) pk st=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x y\/ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases bk0:ab5 (q1 t k nx) rl s hd p tl q (sf::sfs) pk st with | none=>rw [bk0] at hgo;cases hgo | some st'=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 (q1 t k nx) rl s hd p tl q (ab1 tl) pk st=some st':=st1▸bk0
     obtain ⟨hst',hbk⟩:=ad3 ht tl q p pk st st' hst hq htl hkP bk
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk y hy';exact .inl ⟨a,b,k',h1,h2,hh1,(Perm.cons x.1 p').trans hm,k'',e'⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk x hx';exact .inr ⟨a,b,k',h1,h2,hh1,(Perm.cons y.1 p').trans hm,k'',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩) (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx i0 i1 i2 i3 s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (hi0:u9o R T i0) (hi1:u9o R T i1) (hi2:u9o R T i2) (hi3:u9o R T i3) (h:ab8 (q1 t k nx) i0 i1 i2 i3 T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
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
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->stOk R T h1->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hh1 hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hh1 hpk) k' (by omega) tl
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 ht (k:=k) (nx:=nx) (rl:=s.length - 2) wi s [] 0 (i0,i1,i2,i3,hs) ho' ⟨hi0,hi1,hi2,hi3⟩ fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hh1 hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hh1 hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC256 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
 have hi:∀ i,u9o R T (aa8 (toC16 t.cuts) i):=aa8_u9o (ht rfl).1
 have lp:∀ (Ws:L LN) hs,k7b_0l (q1 t k nt) (aa8 (toC16 t.cuts) 0) (aa8 (toC16 t.cuts) 1) (aa8 (toC16 t.cuts) 2) (aa8 (toC16 t.cuts) 3) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0l at hl;cases h1:ab8 (q1 t k nt) _ _ _ _ T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) (hi 0) (hi 1) (hi 2) (hi 3) h1) (ih hs' hl st)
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
 | 0,st,a=>(a,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→Nat→List Nat→BS→List (List Nat)
 | 0,_,_,_=>[]
 | n+1,pm,pn,st=>
  let s:=rf st
  let (rm,s1):=if s.1%2=0 then (pm,adv s 1) else ((s.1>>>1)&&&((1<<<nw)-1),adv s (nw+1))
  let s1:=rf s1;let kp:=mW pn s1.1;let s2:=rf (adv s1 pn.length)
  let (nn,s3):=if s2.1%2=0 then (1,adv s2 1) else if (s2.1>>>1)%2=0 then (2,adv s2 2) else if (s2.1>>>2)%2=0 then (0,adv s2 3) else ((s2.1>>>3)&&&15,adv s2 7)
  let p:=rSt ws w nn s3 kp
  gW (mW rs rm) (gW p.1 [])::rSs rs ws w nw n rm p.1 p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n 0 [] (0,0,d)
def u8 (w:Nat):List Nat:=[w&&&0xffffffffffffffff,(w>>>64)&&&0xffffffffffffffff,(w>>>128)&&&0xffffffffffffffff,(w>>>192)&&&0xffffffffffffffff,(w>>>256)&&&0xffffffffffffffff,(w>>>320)&&&0xffffffffffffffff,(w>>>384)&&&0xffffffffffffffff,(w>>>448)&&&0xffffffffffffffff]
def gB:List Nat->List (List Nat) | a::b::r=>(u8 a++u8 b)::gB r | [a]=>[u8 a] | []=>[]
end Packed
open Packed
abbrev LA:=@LevelN_append
def g_bank:=gB [0x7777777700000000fafafafafafafafafff0fff000000000ff00ff0000000000fff0fff0fff0fff00a0a0a0a0a0a0a0a8888888888888888ffff000000000000,0xc8c8c8c8c8c8c8c8fff000000000000000aa00aa00aa00aafff0ff00fff0ff00aaaa000000000000aaaa0000aaaa0000c0c0c0c0c0c0c0c0aaaaaaaa00000000,0xccc0ccc0ccc0ccc030303030303030300000ccccccccccccffffcccccccccccc888a888a888a888a33303330333033303333000033330000fff0ff0000000000,0x222222222222222200f000f000f000f0ffc0ffc0ffc0ffc08a8a8a8a8a8a8a8affccffccffccffcccccccccc00000000cccc0000cccc0000f0f00000f0f00000,0xffff00000000fff00000fff000007070707070707070cccc0000000000000000f0f0f0f0f0f000ff000000ff000088880000888800008888888800000000,0x3f3f3f3f00000000fff0ff00ff00ff0077770000777700000c0c0c0c0c0c0c0cff88ff88ff88ff88333333330000000000cc00cc00cc00cc4444444444444444,0x2a2a2a2a2a2a2a2abbbb0000bbbb0000ff33ff3300000000ccccffff0000000088888888aaaaaaaafafa0000fafa0000f8f8f8f8f8f8f8f88888aaaa8888aaaa,0xcccccccccccccffaaffaaffaaffaa33330000000000003300330033003300f0f0f0f000000000ffffff00ff00ff0000ff00ff000000004444cccccccccccc,0x7770777077707770fcfcfcfcfcfcfcfcfff0fff0f0f0f0f0aaaa222222222222aaaa0a0a0a0a0a0a7777ffff00000000f0f00000000000000000aaaaaaaaaaaa,0x8888000000000000cc00cc00cc00cc00ffccffcc000000005555ffff00000000ff88ff8888888888ffc0ffc0c0c0c0c0a0a0a0a0a0a0a0a0ff55ff5500000000,0xeeeeeeeeeeeeeeee0000fff0fff0fff0aa0aaa0aaa0aaa0a7700770077007700505050505050505055550000555500000a0aaaaa0a0aaaaa7777000000000000,0xf000f0f0f0f0f0cfcfcfcf00000000fafa0000000000003f003f003f003f00ccc0ccc000000000bbbb000000000000fcfc0000fcfc00000f00ff000f00ff00,0xc4c4c4c4c4c4c4c4fff0333033303330babababababababa777577750000000088aa88aa88aa88aa8888ccccccccccccf5f50000f5f500008888aaaaaaaaaaaa,0xc00cccccccccc3232323232323232aaaa8888888888887770777000000000ff000000ff0000000f0f0f0f00000000000aaaaaaaaaaaaaf000f000f000f000,0xfffff0f0f0f0f0f0ccc000000000000033330000ffff0000faf0faf0faf0faf0000a00aaaaaaaaaa4444cccc4444cccc00ff0000000000003737373700000000,0xc0f0c0f0c0f0c0f0aaaaffff00000000fafaf0f0fafaf0f08a8a8a8a000000000f0f00000f0f0000ffaaffaa00000000aa88aa88aa88aa88aaa0aaa0aaa0aaa0,0x5555555500000000ffc0ffc000000000ff88ff8800000000888a88aa888a88aabbbbbbbb00000000f0faf0faf0faf0fa8888ffff000000005555000000000000,0xa000aaaaaaaaa8880888088808880ffaaff00ff00ff00000a000a000a000a00fa00fa00fa00faff8aff8a888a888a0f0fffff000000005050f0f0f0f0f0f0,0xaa00aaaaaaaaaac0c0f0f0c0c0f0f00a0a0a0aaaaaaaaa888a888a0000000088888888cccccccc8888cccc8888cccc5050f0f05050f0f08080808080808080,0xffaaff0000000000fafafafa0000000022222222aaaaaaaac0c0c0c0cccccccc7777555500000000cecececececececeff80ff80ff80ff80aa00aa00aa00aa00,0x880088008800883333ffff00000000aaa0aa00aaa0aa00d0d0d0d0d0d0d0d0ccff0000ccff00000808080808080808dddddddd00000000ff0aff0aff0aff0a,0x77770000555500008888aaaa000000000f000f000f000f0050f050f050f050f00f0f0000000000002222222200000000c8c80000c8c800005550fff0fff0fff0,0xa0aaaaaaaaaaaaa0f0a0f0a0f0a0f0a77770000ffff0000fff500005555000000770077000000000000fff00000fff0fafaaaaafafaaaaaf8f80000f8f80000,0xffaaff00ffaaff002a2a2a2a0000000070707070f0f0f0f0bbbb33330000000088880000aaaaaaaac8c8fafac8c8fafaaaaaaa00aa00aa00ffccffcccccccccc,0xaaaafafafafafafa30303030f0f0f0f044444444ccccccccbbbb00003333000088880000aaaa000088880000ffff0000fffcccccccccccccffc8ffc8c8c8c8c8,0xff70ff70ff70ff703c3c3c3c3c3c3c3c0a0a0a0a00000000cc44cc44cc44cc444444ffff00000000ff0fff0f00000000eaeaeaeaeaeaeaeaff33ff00ff33ff00,0xeeeecccceeeecccc8c8c8c8c8c8c8c8cf5f5000000000000f8f8f8f8fafafafa8a8a8a8a0a0a0a0affff8888888888883330330033303300faf00000faf00000,0xfafac8c8c8c8c8c8ff30ff30ff30ff3000000000fff0fff055550000ffff00000505ffff00000000dddd0000dddd000000cc00ccccccccccfcfcfcfc00000000,0xf4f4f4f4f4f4f4f488880000ccccccccc8c0c8c0c8c0c8c0eeeecccccccccccc0000fcfcfcfcfcfc2a2a2a2a0a0a0a0a8880888000000000ffffc8c8c8c8c8c8,0xfff8ff888888888837370000000000007777444444444444ff22ff22ff22ff222222000022220000f5f5f5f500000000fcfcccccfcfccccccc88cc88cc88cc88,0xf0f0c0c0c0c0c0c0fcfc0000000000008a8a8a8aaaaaaaaa6666666666666666ff88ff88ff00ff00fff0f0f0f0f0f0f077707770fff0fff0c8c8fafafafafafa,0xfff00000f0f00000c0c0c0c0f0f0f0f0fff3000033330000fafaf0f0f0f0f0f0c0c0f0f0f0f0f0f00000fafafafafafa8888aaaa0000aaaa3737000037370000,0x88808880fff0fff0ccc0fff0fff0fff0f030f030f030f03030f030f030f030f0aa22aa22aa22aa22cccfcccf00000000cceecceecceecceeaa88aa8800000000,0xaa80aa80aa80aa80aaa0000000000000fff5fff500000000ffc8ffc8ffc8ffc8222a222aaaaaaaaa7f7f7f7f0000000088ff000088ff0000777f777f00000000,0x2222aaaa2222aaaacccc0000ffff00000e0e0e0e0e0e0e0e00f0f0f000f0f0f02a2a0a0a2a2a0a0aff77ff7700000000000000f0f0f0f0f0ffff000f00000000,0x3737ffff00000000888f888f00000000002a002a2a2a2a2aff44ff44ff44ff44f3f30000f3f300000c0ccccc0c0cccccfcfcfcfcf0f0f0f0f3f0f3f0f3f0f3f0,0x3a3a3a3a3a3a3a3a00000000fff0ff00f8f88888f8f88888f7f7f7f7000000005555ccccccccccccccc4444444444444222aaaaaaaaaaaaa0404cccccccccccc,0x2a002aaaaaaaaa323032303230323077777700770077007770770077707700cc00ccccccccccccff77ff77ff00ff000000888888888888cacacacacacacaca,0x880088aaaaaaaaffffaaaaaaaaaaaaaaaa0000ffff0000ffa0ffa0ffa0ffa03f3f00003f3f00003330333000000000888a888aaaaaaaaa5544ffccffccffcc,0x8880fff0fff0fff05500550055005500f0fcf0fcf0fcf0fcff330000ff33000000fc00fc00fc00fc33303330fff0fff00f0c0f0c0f0c0f0cff0cff0cff0cff0c,0xcffccffccffcceaeac0c0c0c0c0c0444cccccccccccccfffaff00000000000008888888888888fafa323232323232fff0c0c0c0c0c0c0bbb0333033303330,0xccc0ccc0ccc05550fff05550fff000880088ccccccccf7f7f7f7f0f0f0f07770fff07770fff07878787878787878aaa0aa00aa00aa00aaa2222222222222,0xc0c0ccccc0c0cccc0000fff000000000ffffc0c0c0c0c0c0ffa0ff00ffa0ff00cfcfcccccfcfcccc80808080f0f0f0f0ccc0cc00ccc0cc00ffc0ffc0ff00ff00,0xafafafaf00000000ff50ff50ff50ff50f8f8fafaf8f8fafa08080a0a08080a0a0404cccc0404cccc0aaa0aaa0aaa0aaa00aaaaaa00aaaaaaf0f0ffff00000000,0x5544554455445544ccc00000ccc000008a8a0a0a8a8a0a0a8a8aaaaa8a8aaaaaaa8aaa8aaa8aaa8a00aa00aa00000000fafafafaf0f0f0f0ffaa0000ffaa0000,0xff550000ff55000000aa000000aa0000a0a00000a0a0000022aa22aa22aa22aa8800880088008800f2f2f2f2f2f2f2f2fff0ffff00000000bbbbaaaabbbbaaaa,0xffcc0000ffcc0000cfcf0000cfcf0000ffffff00ffffff00f3f3f0f0f3f3f0f0a8a8a8a8a8a8a8a80a0a00000a0a000000f0000000f00000f3f3f3f300000000,0xfcfcccccccccccccf8f8f0f0f8f8f0f000fa00fafafafafa0008cccc8888cccc3330ff003330ff00fff0330033003300ffaaff88888888887770fff0fff0fff0,0xff33ff00000000003f3f00000000000033cc33cc33cc33ccf0f0303030303030ffbbff0000000000ccffccccccccccccc0c0cccccccccccc0c0ccccccccccccc,0x7070707000000000070707070000000070f070f070f070f0aaaa000a000a000af0f0505050505050bbbabbbabbbabbba8a8a000000000000ccc0fff0ccc0fff0,0x3b3b0a0a3b3b0a0ac4c4c4c4ccccccccfafa0000fafafafac8c8c8c8fafafafa0022002200220022eeee0000eeee000000ee00ee00ee00ee3b3b3b3b00000000,0xbabababa00000000baba0000baba0000fff3fff3000000003f303f303f303f30333f0000333f0000aaff0000aaff0000ffff0a0a0a0a0a0a7777333300000000,0xccfcccfcccfcccfccc0ccc0ccc0ccc0cf0f00000ffff0000f0c0f0c0f0c0f0c0f050f050f050f050a0a0a0a0000000003333ccccccccccccffc0ffc0ffccffcc,0x700070707070707777cccccccccccc7770ff007770ff00888a00aa888a00aafffaffc8c8c8c8c83030f0f03030f0f0cf00cf00cf00cf000fff00000fff0000,0xcccecccecccecccefffaff00fffaff00fac8fac8fac8fac8c8fac8fac8fac8fa7575757500000000ff80ff80fff0fff0888a0000888a0000ffc8ffc800000000,0x3333330033003300ff00fff0fff0fff0ccc0fff0000000008a8affff00000000008a008a008a008accc0ffff000000005555777700000000ff8aff8aff8aff8a,0x7474747474747474ff77ff00ff77ff007070f0f07070f0f02a0a2a0a2a0a2a0a0a8a0a8a0a8a0a8a0a2a0a2a0a2a0a2a8f8f8f8f000000008080f0f08080f0f0,0x8888080808080808cccc444444444444aa0aaa0a0a0a0a0aaa0aaaaaaa0aaaaaffc0ffc0fff0fff0ffff30303030303088f888f888f888f8fa0afa0afa0afa0a,0x7777000033330000ccc4ccc4ccc4ccc4c8c8c8c8000000003700370037003700ffff4444444444444444ffff44444444ffff222222222222ddddffff00000000,0xffff00cc00cc00ccff30ff00ff30ff00ffff0c0c0c0c0c0cc8c8c0c0c8c8c0c0ffaa00000000000070707070505050503b3b3b3b0a0a0a0abbbb0000ffff0000,0xfcfc0000f0f00000ccc0ccc0c0c0c0c0fffcfffc00000000fffcfffcfffcfffcddddddddccccccccaaa0aa0000000000ffc0ff00ffc0ff002a2aaaaa2a2aaaaa,0xa2a2a2a2a2a2a2a2ffffff0000000000ddddcccccccccccc2a2a2a2a22222222ccc0ccccccc0cccc222a222a222a222a080808080a0a0a0af8f80000fafa0000,0x330000003300003030000030300000afaf0000afaf00004444444400000000fff0fff0ff00ff00c0ccc0ccc0ccc0ccff33ff33ff00ff00ffccffccff00ff00,0xb0b0b0b0b0b0b0b0f0000000f00000000500ff000500ff00f3f3f3f3f0f0f0f0f5f5f5f5f0f0f0f000cc000000cc0000c0c00000c0c00000f5f5f0f0f5f5f0f0,0xaaa0222022202220c8c00000c8c000003737370037003700ff77ff00ff00ff008888f8f8f8f8f8f80000ff000000ff00eeeeaaaaeeeeaaaaeeaaeeaaeeaaeeaa,0xcfcfccccccccccccff00ff88ff88ff88f0f0707070707070f0f0f8f8f8f8f8f8ff70ff70707070700000f8f8f8f8f8f8f8f8000000000000000a888a888a888a,0x888aaaaa888aaaaafff5000000000000ff0aff0a00000000fffaff00ff00ff00fefeccccccccccccff05ff0500000000c8c8ffff00000000f8f8888888888888,0xff77ff5500000000aaaa002200220022ccc4ccc444444444aabb000000000000fafa0000f0f00000baba000000000000baba000030300000ff88ff88ffccffcc,0xf8f8f8f8000000007a7a7a7a7a7a7a7a7f007f007f007f008888c8c8c8c8c8c8ccc0cc00cc00cc00888888aa88aa88aa00aa0022002200220000ff00ff00ff00,0xccccc0c0c0c0c0c0aaaaeeeeeeeeeeeefff00000ff00000000003030303030308f8f8f8f88888888f8f8f8f8f0f0f0f08a0a8a0a8a0a8a0af7f70000f7f70000,0x3232000032320000fefeccccfefecccca0a0000000000000f4f44444f4f44444ffbbff00ffbbff004040f0f04040f0f0dddd000000000000ffddffdd00000000,0xffff00aa00aa00aaafaf0000000000007070505070705050ff330000000000007777555533330000d0d0d0d0f0f0f0f00a0affff00000000aa88aa8888888888,0xaa2aaa2aaa2aaa2aaa80aa800000000050505050f0f0f0f0aaa00000aaa00000ffccffff00000000cfcfffff00000000baba303030303030cc88cc00cc88cc00,0xbbaabbaabbaabbaaeaeaeaea00000000ffbbffbbaaaaaaaaff33ffff00000000ff30ff3000000000babababa303030303f3fffff00000000ff3fff3f00000000,0xaaa0aaa000000000aabbaabb00000000aabb0000aabb000075750000757500008a8a00008a8a0000f3f3000000000000aaaa020202020202f3c0f3c0f3c0f3c0,0xf000f0fff0fff0ccc0cc0000000000008800aa008800aa5550550055505500fff3fff3f0f0f0f00000ffccffccffccffffffccffccffcc000c000ccccccccc,0x44cc44cc44cc44cc0f00ff00ff00ff002222aaaaaaaaaaaa0f0ff0f0f0f0f0f05555550055005500ff33ff00ff00ff000088008888888888c8c88888c8c88888,0xcc00cc000000004c4c4c4c4c4c4c4c2020202020202020ff0fff0fff00ff00cfcfcfcfccccccccff0fff00ff0fff00ff0f0000ff0f000000a000a000a000a0,0xffccff00ffccff00003000300030003000c000c000c000c0ff55ff00ff55ff00ddddccccddddcccc0c0c0c0ccccccccc88cc88cc88cc88cc3322332233223322,0xf0ff0000f0ff0000000f0000000f00000c0c0c0c00000000c0c0c0c0000000000c0c00000c0c0000000c000c000c000c0cfc0cfc0cfc0cfcfcf0fcf0fcf0fcf0,0x8880aaa0aaa0aaa0000accceccceccce0504ffccffccffccfffaffaa888a88aa333cffccfffcffcc0000cccc0000ccccf0f03030f0f03030f000f0f0f000f0f0,0xff70ff7000000000ff80ff8080808080000a00aa888a88aaccccffccffccffcc3330330033003300fff5ff00ff55ff00fff0ffc0c0c0c0c05550777077707770,0xffbbff00ff00ff000008008888888888fff8888888888888f7f7777700000000ffff7777000000008880fff08880fff0ff77ff00000000007770000077700000,0xfafa0a0a0a0a0a0a0a0afafafafafafafafafa00fa00fa00c8c80000000000000000c8c8c8c8c8c8ff37ff3700000000c8c8fafa0000fafabbbbbb00bb00bb00,0x37373f3f00000000ffd5ffd5c0c0c0c03f373f37000000003f3b3f3b00000000cc88ffaa000000003f2a3f2a00000000f8f8f0f0fafafafaffff000a000a000a,0xc8c8c8c8cccccccc00300030f0f0f0f055505500fff0ff00aa88ffcc000000002a2a3f3f000000003b3b3f3f00000000ccc0fff00000fff0004400cccccccccc,0x8880aaa08880aaa0aaaaaa88aa88aa88aa88ffccffccffccfcf0fcf0f0f0f0f0ff75ff7500000000ff8aff8a000000000000fffcfffcfffc3f303f3000000000,0x888aaaaaaaaaaaaa3030f0f0f0f0f0f033300000000000003333333033303330ffffccc0ccc0ccc0f8f88888fafaaaaa888a888a000a000a222a000aaaaaaaaa,0xff50fff0fff0fff0ff44ffccffccffccccc00000c0c00000aaa2aa2222222222222a22aaaaaaaaaaccc4cc4444444444444c44ccccccccccfff0ccc0ccc0ccc0,0x7f7f00007f7f00007777f7f700000000fff0ffc0ffc0ffc000aa000a000a000a008800aa00aa00aaffaaff88ff88ff88aa88aa00aa00aa00ff88ffccffccffcc,0xf8f80000ffff0000f8f80000f0f0000080f080f080f080f0f070f070f070f0707788778877887788f8f0f8f0f8f0f8f0f8f80000f8f8f8f80707ffff00000000,0xc0c0c0c0c0c030ba30ba30ba30ba7722772277227722ff0aff0a0a0a0a0a3b0a3b0a3b0a3b0a0afa0afa0afa0afa6666666600000000bbbb8888bbbb8888,0xaa0aaa0aaaaaaaaa88f8000088f80000fff00000fff0fff0000fffff00000000eafaeafaeafaeafa88bb000088bb0000ff30ff30303030308b8b8b8b00000000,0xff11ff11000000003333303030303030cccceeeeeeeeeeeeaafaaafafafafafaaa0a0a0aaa0a0a0a7770777077007700f8f80000888800000808888808088888,0xff44ff4400000000ff22ff00ff00ff00d0d0f0f0f0f0f0f0ddd0ddd0ddd0ddd0ff22ff2222222222ddd0ddd000000000ff22ff2200000000dfdfdfdf00000000,0xc800c800c800c8c8ff0000c8ff0000ffa0ff00ff00ff005a5a5a5a5a5a5a5a5f5fffff00000000ff5fff5f00000000ffa0ffa000000000cc80cc80cc80cc80,0x808cccc0808ccccf5f5ffff00000000c4c4ccccc4c4ccccfff50000fff50000c8c80000cccccccccdcdffffccccccccfbfb3333000000003030303000000000,0xff50ff50000000000808ccccccccccccbbbb0000aaaa0000f5c4f5c4f5c4f5c488880000cccc00008888cccc0000cccc77773333555500008888cccc00000000,0xcc44cccccc44ccccc0c8c0c8c0c8c0c8ffaa3322332233220f0affaa0f0affaac0c4c0c4c0c4c0c4cc88ffaacc88ffaacf8acf8acf8acf8a3f2a3f2a3f2a3f2a,0x5454fcfc5454fcfceaeac0c0eaeac0c0ddddffffcccccccc5454fcfcfcfcfcfccc44cccccccccccc000000aa00aa00aaffddffddccccccccff55ffff00000000,0xff55ff0000000000c4c4c0c0c4c4c0c0fcfccccc000000003f3f0f0f333300003f3f0f0f000000000b0b0a0a0b0b0a0a5544ffcc5544ffccbaba3030baba3030,0x8a8aaaaa00000000aa8aaa8a00000000eaeaeaeac0c0c0c0c8c8c8c8c0c0c0c0cececececcccccccaa88ffccaa88ffcc7575303075753030d5d5c0c0d5d5c0c0,0xc0c0000000000000082a082a082a082a3f0c3f0c3f0c3f0c003f003f00000000151515150000000055405540554055408a8a0a0a00000000dddd555500000000,0xfff3000000000000ff0cff0c00000000fcfcffff00000000ffff030300000000ff03ff0300000000fffc000000000000aaaa2a2a2a2a2a2aaaaa808080808080,0x75750000ffff0000008a008a8a8a8a8aaaaa080808080808ff0cff0c0c0c0c0c0c0cffff000000000808aaaaaaaaaaaa0808aaaa0808aaaaf3f3ffff00000000,0x5544554400000000aa88aaaaaa88aaaa00cc00ccffccffccfcf00000fcf00000aaaa8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaa202020202020ffcfffcf00000000,0x8080a0a08080a0a0bbbbaaaa00000000ffccff0000000000aa88aa00aa88aa00ccf0ccf0ccf0ccf0aaaa00880088008800c000c0f0f0f0f00088aaaaaaaaaaaa,0x333f0000ffff000088808880aaaaaaaa8880aaaa8880aaaaddd5ddd500000000777077705550555080808080a0a0a0a0444455550000000008080a0a0a0a0a0a,0xf000f000f0aaaaaa0aaa0aaa0aff0fffff0000000044c444c444c444c4ccc0ccccccccccccfff0555055505550cccfcccccccfccccfffffff0fff0fff0,0x88c888c8c8c8c8c83f003f0033003300ff0fff00000000002a2a22222a2a22228a8a88888a8a8888a8a88888a8a88888c4c44444c4c44444fafaaaaa00000000,0xaaaacccccccccccc5555aaaaaaaaaaaa0f0f0f000f000f00ff0fff00ff00ff00ff00ffccffccffccffccff00ff00ff00ff55ff00ff00ff0000ff00aa00aa00aa,0xbbbbaaaaaaaaaaaa55554444444444448a8a0a0a0a0a0a0af000f0f0f0f0f0f0f0f0f000f000f000ccccfcfcfcfcfcfc00ff00cc00cc00cc0a0a020202020202,0xf888f888f888f888bb88bb88bb88bb887744774477447744eecceecceecceeccf500f500f500f500ff88ff00ff88ff004444c4c4c4c4c4c4fafaaaaaaaaaaaaa,0xf0f0000ffff0000fafafafaaaaaaaaaf8f8f8f888888888cfcccfcccfcccfcca0aaa0aaa0aaa0aa8f888f888f888f8800f000f000000000aafaaafaaafaaafa,0xcdcdcdcd000000005f5f00005f5f0000ecececececececec222200000000000002020202020202020000eeeeeeeeeeeeeeee000000000000e0e0e0e0e0e0e0e0,0x8c0c8c0c8c0c8c0cffff505050505050dcdcdcdcdcdcdcdcbbbbbbbbaaaaaaaa4444000044440000f5f50000ffff0000c4c4c4c400000000cececece00000000,0xfafaf0f000000000eeeecccc00000000f5f0f5f0f5f0f5f0ddccddccddccddcc00aa000000000000ff550000000000000000ffaaffaaffaaf0a0f0a0f0a0f0a0,0xfff0f0f0fff0f0f02a2a2a2aaaaaaaaa0a0aaaaa00000000aa22aa2200000000a0a0f0f0a0a0f0f0a8a80000a8a80000afaf0f0f000000008c8c0c0c8c8c0c0c,0xeeeeeeeeaaaaaaaafcfcf0f0fcfcf0f0ffcc000000000000cfcf00000000000003030000030300000000fcfc0000fcfcfc00fc00fc00fc00fc30fc30fc30fc30,0xffff00f000f000f0ff0f000000000000ccfc0000ccfc0000ccc0ccc0cccccccc000f0000ffff0000333f333f00000000fcccfcccfcccfcccaa88aa88aa00aa00,0xcccc0c0c0c0c0c0caaaaa0a0a0a0a0a0f5f5f0f0f0f0f0f0cc0ccc0c0c0c0c0caa00aaaaaaaaaaaafcfc0000cccc0000a0a0aaaaa0a0aaaa00cccccc00cccccc,0xff00cc00ff00cc000000ffcc0000ffcc10105050101050501050105010501050f000ff00f000ff00fa00fa00fa00fa00fcfcfcfccccccccccccccc00cc00cc00,0xfffcffccccccccccfff0707070707070000a88aa888a88aa0000f0f00000f0f0ffffccccffffccccf0f000f0f0f000f0f0f0f000f0f0f00000ff00cc00ff00cc,0xfff03300333033000008aaaa8888aaaa333c33ccfffcffcc0000c0f0c0f0c0f0330cffccffccffcc554cffccffccffcc0008ffccaa88ffcc000000f0faf0faf0,0xfff22222222222227777888888888888007700000000000088bf000088bf000088888800ff00ff0087878787f0f0f0f07777cccc4444cccc8787878700000000,0x6666eeeecccccccc888c00cc888c00cc00aa0088cccccccc7a7a7a7a5a5a5a5a0008cccccccccccc000400cccccccccc3636cccc3636ccccff00ffc8ffc8ffc8,0x78785a5a78785a5a5555ffccffccffccffc0ffc033003300fff0303030303030aabf00000000000077705550fff0fff0aabf0000003f0000aaaa0a0a2a2a0a0a,0xffc4ffc4ff44ff44cccc000c000c000c3330fff0fff0fff0222a0000aaaaaaaa787878785a5a5a5a222a000aaaaa000a333b000abbbbaaaa8880aaa0fff0fff0,0x888aaaaa8a8aaaaafff0ff0033303300fff0000033300000ff00330033003300ff0cffccffccffccaaa88888888888880000fff0f0f0f0f0fffdccccddddcccc,0xffaaff0a00000000ff55ffdd00000000ffaaff88000000008888222222222222ff77ff3300000000ff88ffcc000000007f7f3f3f00000000ff80ffc0ffc0ffc0,0xff70ff70fff0fff077aa77aa77aa77aa88fa88fa88fa88fafa72fa72fa72fa72ff70ff00ff70ff000202aaaa0202aaaa7777775500000000ff55fff500000000,0xbbbb8888888888888880880088808800f8f8888800000000888f0000888f00007740774077407740d8d8f8f8d8d8f8f8999999990000000074747474fcfcfcfc,0xf2f2f0f0f0f0f0f0ffd0ffd0d0d0d0d0ffff020202020202fdfd0000000000008888880088008800777770707070707088888080808080800808888888888888,0x4444f4f4f4f4f4f4f4f4444444444444ccccffffcccccccc4040f0f0f0f0f0f040f0f0f040f0f0f0bfbf0f0f000000004f00ff004f00ff00ffb0ff00ffb0ff00,0xc800c8fafafafafac8fac800000000c8c80000ffff000037370000ffff0000cacacaca000000003a3a3a3a00000000d8d8fafad8d8fafa8888000088888888,0xcdcdffff00000000fefecccc0000000037370000050500003737050500000000c8c8fafa00000000c8c80000fafafafafbfa3300fbfa3300c8fa0000c8fa0000,0x3b3b0000000000003232000032323232c8c80000c8c8c8c8fac8fac8c8c8c8c8c8cc00ccc8cc00cccdccffcccdccffcc3332330033323300ccc8cc00ccc8cc00,0xc4c4cccccccccccc3b3b0a0a000000003b3b0a0a33330000f7f73333000000003b3b333300000000ccc4ccc400000000ffc4ffc4c4c4c4c43b3bffff00000000,0xcf8acf8a00000000dcfc0000dcfc00003230000032300000ff73ff7350505050f5f5f500f500f5003b3b0a0a0a0a0a0a0a0acecececececef5f5c4c4c4c4c4c4,0xff75ff75303030300044ccccccccccccffaa0f0a0f0a0f0a0f0affaaffaaffaacc88ffaaffaaffaaffaacc88cc88cc88cc88ffaa0000ffaacc88ffff00000000,0xc8c8f0f0c8c8f0f05a5af0f05a5af0f0ffffcccc4444ccccd8d8f0f0d8d8f0f06666cccc6666cccc0088ccccccccccccffffff5500000000ff77ff5533330000,0xaaaf000f00000000aabb003300000000baba303000000000abab030300000000eaeac0c0000000007777ffff33330000dddd0000cccc0000c8c8c0c0fafaf0f0,0x5555ccccddddccccaaaacccc8888ccccff77ff33555500008a8acfcf000000005555f0f05050f0f0aaaacccceeeecccc5555cccc4444cccc5550ff005550ff00,0xaa88ffcc0000ffcc75753030ffff3030d5d5c0c0ffffc0c0c8c8fafac0c0f0f0ffbbff00ff33ff004040f0f0c0c0f0f0ff80ff80ff00ff005555f0f0f5f5f0f0,0xc4c44444cccccccc2a2a0a0a00000000aa88aa0000000000aa88aaaa00000000aabb0000003300002a2aaaaa00000000aa2aaa2a0000000055405540ffc0ffc0,0x2a2aaaaa0000aaaaffc0000000000000aabfaabf00000000aabf0000aabf00002a2affff000000002a2a2222000000008a8a888800000000a8a8888800000000,0x330c330c330c330cfdfd000055550000ff00ffc0ffc0ffc0ffc0ff00ff00ff002a2aaaaaaaaaaaaad5d5c0c0c0c0c0c0aa80aa80808080802828282828282828,0xcfc0cfc0000000008a8aaaaa0000aaaababa0000ffff0000008a008aaaaaaaaa75750000000000008aff00008aff0000f7f7555500000000ffff000c000c000c,0xffbb0000aaaa000000880000aaaaaaaaaa88aaaaaaaaaaaaaa88aaaa0000aaaaaabb0000ffff0000aa88ffff000000007575303030303030ff30ff00ff00ff00,0xf7f7f5f5f0f0f0f0f7f7f5f5000000002a2aaaaa2222aaaaeafa0000eafa0000f8fa0000f8fa0000aaaaaa22aa22aa22fff30000f0f00000ff77000055550000,0xccfc000000f0000088888888080808083c3c3c3cf0f0f0f0ddd0ddd05550555066666666aaaaaaaa2a2a0a0a22220000008800aaaaaaaaaa7770555077705550,0x33003300ff00ff00ccc0cccc00000000cccfffff00000000333f000000000000777f0000777f000088808880aaa0aaa0f7f70000f5f50000ff80ff80ffa0ffa0,0xaa2aaa2a222222220000ccfcccfcccfcccfc000000000000bb3bbb3b00000000cccfccccccccccccccccccc0ccc0ccc0ccc0cccc0000ccccfffc0000cccc0000,0xcccf0000cccf0000bbbabbaabbbabbaaaaafaaff00000000aaaf0000aaaf0000888c88cc888c88cc08088888aaaaaaaa3b3bbbbb00000000aa0aaaaaaaaaaaaa,0xff0000ff00ff00ccfc0000fcfc0000aafa0000fafa000022322232323232323330000030300000888a888a8a8a8a8a0808aaaa8888aaaa2a2aaaaa22222222,0x8800cc00cc00cc70703030303030308080c0c0c0c0c0c05555f0f0f0f0f0f0cc88cc00cc00cc00c8c8c0c0c0c0c0c055550000f5f50000aaaa00000a0a0000,0x88888a8a8a8a8a8a5550550055005500a8a8888888888888c4c44444444444442a2a0a0a0a0a0a0a0a0a8a8a8a8a8a8a0a0a2a2a2a2a2a2ac4c4c0c0c0c0c0c0,0x22aa22222222222288aa8888888888880a0a0aaa0aaa0aaa444444cc44cc44cc2a2a2222222222228a8a8888888888888888a8a8a8a8a8a8ffaaff0aff0aff0a,0xff880000ff880000f080f080f080f0808f8f00008f8f000070700000707000000070007000700070ff08ff08ff08ff0800f800f800f800f80aaa0a0a0a0a0a0a,0x8f8f88888f8f88888088808880888088880888088808880808880888088808887272727272727272f7f7f0f0f7f7f0f0ff770000ff7700000077000000770000,0xf1f1f1f100000000f1f10000f1f10000ee22ee22ee22ee2222ee22ee22ee22ee2e2e2e2e2e2e2e2eff888888ff88888880808080888888880808080888888888,0xfdfd0000fdfd0000f2f2f2f200000000f2f20000f2f2000000ee00eeeeeeeeee0e0e0e0eeeeeeeee0e0eeeee0e0eeeeeee0eee0eee0eee0e0eee0eee0eee0eee,0xf2f2f2f222222222f2f22222f2f222222f222f222f222f2222f222f222f222f2f222f222f222f22222220000ffff00002f2f2f2f00000000fdfdfdfd00000000,0x4400ff004400ff0000bb000000bb0000bb000000bb000000b0b00000b0b00000f4f4f4f400000000f4f40000f4f4000000002222222222222f2f2f2f22222222,0xb3b3b3b300000000b3b30000b3b30000ecececec00000000ff44ff4444444444f4f4f4f44444444444f444f444f444f4f444f444f444f44444ee44ee44ee44ee,0x5f5f0000000000000000a0a0a0a0a0a0ffffa0a0a0a0a0a0a0a00000ffff000080808080cccccccc4c4c4c4ccccccccc4c4ccccc4c4ccccccc4ccc4ccc4ccc4c,0xfa000000fa000000cc04cc04cc04cc0432323232fafafafafa32fa32fa32fa3232fa32fa32fa32facd00cd00cd00cd00ff32ff32ff32ff32c800c800c800c800,0xace0ace0ace0acece0ace0ace0ace0a0a0a0000ffff000008080808cccccccccc08cc08cc08cc083b3b00003b3b0000c4c40000c4c4000000fa000000fa0000,0x73737373000000008c8c8c8c0000000073730000737300008c8c00008c8c0000dcdcdcdc0000000000000a0a0a0a0a0a0a0a000000000000cececece0a0a0a0a,0x7373737350505050dcdcdcdc505050507373505073735050735073507350735050dc50dc50dc50dcaf8caf8caf8caf8cdc50dc50dc50dc50cc40cc40cc40cc40,0x3377000033770000cc880000cc880000ba30ba30ba30ba30ae0cae0cae0cae0c54fc54fc54fc54fceac0eac0eac0eac0dcfcdcfcdcfcdcfcff50ff5050505050,0xf0a0f0affaaffaaf0f5f0f500000000f0f50000f0f50000cc88cc88ffaaffaa33223322ffaaffaaccddccdd000000003377337700000000cc88cc8800000000,0xc8c0c8c0c8c0c8cf0faf0fa00000000f0fa0000f0fa000033bb33bb00000000cc44cc440000000033bb000033bb0000cc440000cc440000cceeccee00000000,0xcceeccee00aa00aa33bb00aa33bb00aa0cae0cae0cae0caefc54fc54fc54fc54c0eac0eac0eac0ea00aa0000ffff0000cc44cc44cccccccc0faf0faf00000000,0x4444cccc000000007530753075307530d5c0d5c0d5c0d5c0c4c0c4c0c4c0c4c00faf0faf00aa00aaf0faf0fa00aa00aaf0fa00aaf0fa00aa33bb33bb00aa00aa,0x22220000aaaa0000eeeeccccaaaa0000aa220000aa220000aaee00ccaaee00ccaa880000aa880000a2a20000a2a20000aeae0c0caeae0c0c2a2a00002a2a0000,0xddddcccc00000000a0a00000aaaa0000afaf0f0faaaa00000a0a0000aaaa0000fafaf0f0aaaa0000aa0a0000aa0a0000aafa00f0aafa00f0bbbb3333aaaa0000,0xf5f5f0f05555000055f500f055f500f0ddddcccc5555000055dd00cc55dd00cccc44cc00cc44cc00f5f5f0f000000000ff88ffccff88ffcc7070303070703030,0xcc88cc88cc00cc008c8c8c8c0c0c0c0cdddd0000ffff00000022002200000000ff22ff22ff00ff00202020200000000000880088000000008080808000000000,0xc4c4c4c4c0c0c0c07070707030303030aa0aaa0a00000000bbbbaaaa333300002222aaaa0000000055445544ffccffcca2a2a2a200000000a8a8a8a800000000,0x55f555f500f000f055dd55dd00cc00ccaa88aa88ffccffcc7575757530303030d5d5d5d5c0c0c0c04444cccc0000cccccc44cc44cc00cc00f5f50000f0f00000,0xfc0cfc0cfc0cfc0c30fc30fc30fc30fccfc0cfc0cfc0cfc0c0c00000ffff000080808080aaaaaaaad5d5d5d500000000d5d50000d5d50000f5f55555f0f00000,0x3030000ffff00000000fcfc0000000002020202aaaaaaaa0303ffff0000000000fc000000fc0000fc000000fc000000aa02aa02aa02aa02fffc0000fffc0000,0xf3f30000ffff0000fff30000fff30000aa08aa08aa08aa08fcfc0000fcfcfcfc0303000000000000fffffcfcfcfcfcfc00fc00fcfcfcfcfcfcfc0000ffff0000,0x20202020aaaaaaaaaa20aa20aa20aa2075007500750075008a008a008a008a0000000c0c0c0c0c0c0c0c0000000000000c0c0000ffff000008080808aaaaaaaa,0xf0f30000f0f300000f3f0f3f00000000f0ccf0ccf0ccf0cc55775577000000005577000055770000303000000000000030300000ffff00004545454500000000,0x33000000000000aa88aa88aaaaaaaa00330000ffff000000220022aaaaaaaaf0c0f0c0ffccffcc0f0c0f0cffccffcc0f0cffcc0f0cffccf0f3f0f300000000,0xcc0000ffff0000aa22aa22aaaaaaaaaa22aaaaaa22aaaa0fcf0fcf00000000f0fcf0fc00000000f0fc0000f0fc000055dd55dd0000000055dd000055dd0000,0x80a080a080a080af8faf8faf8faf8fa80a080a080a080a0000000cc00cc00cc00cc0000000000000fcf0fcf00cc00ccf0fcf0fc00cc00ccf0fc00ccf0fc00cc,0xc0c00000cccc00000c0c0000cccc0000cc0c0000cc0c0000cfcf0f0f00000000fcfcf0f000000000bbbbffff00000000f4f4f0f0f4f4f0f07050705070507050,0xf4f4f4f4f0f0f0f0dddd000055550000f3f3f0f03333000033f300f033f300f022220000aaaaaaaaaa22aa00aa22aa00f3f3f0f000000000ff88ffaaff88ffaa,0xc0ccccc00000000fcfcccccf0f00000cc0ccc0c00000000ccfcccfc00f000f0bbbbaaaaffffaaaababababafafafafaa8a8a8a8a0a0a0a0ff44ff44ff00ff00,0xf3f33333f0f0000033f333f300f000f0ccc0ccc0fff0fff0aa22aa22aa00aa00f3f30000f0f000000088008800aa00aaff88ff88ffaaffaa0b0b0b0b0a0a0a0a,0xfff00000ffff0000cccfcccfccccccccfffcfffccccccccc33300000333000000ff00ff00ff00ff0a222a222a222a222a888a888a888a888c444c444c444c444,0x22a222a222a222a2ccfcccfc0000000088a888a888a888a855f555f50000000055f5000055f50000aafa0000aafa000088c888c888c888c8000f000000000000,0xf000000000000000f00000ffff000000c000c0cccccccc00a000a0aaaaaaaacc0ccc0ccccccccccc0ccccccc0ccccc33f333f30000000033f3000033f30000,0xcfcfcccc00000000c0c00000cccccccca0a00000aaaaaaaaf3f3333300000000a2a22222a2a22222f5f55555000000002a222a222a222a228a888a888a888a88,0xc4c4c4c444444444fafa0000aaaa0000c8c8c8c8888888880c0c0000cccccccc0a0a0000aaaaaaaacc0ccc00cc0ccc00aa0aaa00aa0aaa003f3f333300000000,0x3f3f0000333300008a8a8a8a88888888ccc0ccc0cc00cc00aaa0aaa0aa00aa00f3f3000033330000a2a2a2a222222222a8a8a8a888888888f5f5000055550000,0xccc0c0c0ccc0c0c0aa222222aa222222aa888888aa888888cc444444cc4444440c0ccccc0000cccc0a0aaaaa0000aaaacc0ccc0ccc00cc00aa0aaa0aaa00aa00,0x3333222222222222cccc888888888888ccfcccfcfcfcfcfc3330333030303030aa22aa2222222222cc44cc44444444440022002222222222cc0c0c0ccc0c0c0c,0xf0f0fcfcfcfcfcfc0f0f0c0c0c0c0c0cfcfcf0f0f0f0f0f0a0a0f0f0f0f0f0f0ff00ffaaffaaffaaf0f0fafafafafafa0f0f0a0a0a0a0a0af0f0a0a0a0a0a0a0,0xa0f0a0f0a0f0a0f05f5f5f5f00000000dd00dd00dd00dd00eeeeeeee00000000f0fff0f0f0f0f0f0a0a0aaaaaaaaaaaa00ff00f000f000f0f3f3f0f0f0f0f0f0,0xaaeeaaeeaaeeaaee0033003300000000f300f300f300f3000303030300000000ff55ff55ff00ff00a0a0a0a0f0f0f0f0ffaaffaaff00ff00eeeeeeeecccccccc,0xffccccccffcccccca0a0a0a0aaaaaaaa000f000f000000000ccc0ccc0ccc0ccc]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x6666666666666666
def s0_R:List Nat:=[0,1]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in2 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [31]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0x6e6e6e6e6e6e6e6e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,32,64]
def s1_QM:List Nat:=[1,16,0x80]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 8 0x1249 0x7fff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [63]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 4 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0xacacacacacacacac
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[4,8,32,0x80]
def s2_QM:List Nat:=[1,2,16,64]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 0x1111 0xffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [63]
set_option maxHeartbeats 0 in
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 3 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T:Nat:=0x6ee26ee26ee26ee2
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0xf000f000f000f000,3,[0,1],false):=mkSlice (w:=12) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_3:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_4:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_5:SliceProp true s3_R s3_T (0xff00ff00ff00ff,3,[2,0,1],false):=mkSlice (w:=0) s3_B s2_B s2_L (by decide+kernel)
def s3_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xf000f000f000f000,3,[0,1],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false),(0xff00ff00ff00ff,3,[2,0,1],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
 · exact s3_s_3
 · exact s3_s_4
 · exact s3_s_5
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,5,6,7,9,10,11,13,14],[0,2,3,4,8,12,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def s3_QM:List Nat:=[1,4,8,16,0x100,0x1000,0x8000]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 6 6 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65540,5) else (65538,5)) else (65544,4)) else (bif bt v 3 then (65541,4) else (1,4))) else (65537,2)) else (0,1))
def s3s:=Packed.states g_in4 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_4:=s3s 2 [0x4e904a3c905cb7]
set_option maxHeartbeats 0 in
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 9 [0]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide+kernel)
def s3_x_4:=toC256 s3_d_4
set_option maxHeartbeats 0 in
theorem s3_n_4:2=s3_d_4.length:=rfl
def s3_d_5:=s3s 8 [0xa41de13a7ec07b920262024df]
set_option maxHeartbeats 0 in
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nl:=2) (nx:=s3_x_4) (s3h 14 9 [0xf8d0dabc686fde]) s3_cfg s3_l_4 s3_n_4 rfl (by decide+kernel)
def s3_x_5:=toC256 s3_d_5
set_option maxHeartbeats 0 in
theorem s3_n_5:8=s3_d_5.length:=rfl
def s3_d_6:=s3s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nl:=8) (nx:=s3_x_5) (s3h 15 9 [0x272711]) s3_cfg s3_l_5 s3_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T:Nat:=0x6a6a6a6a6a6a6a6a
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,8,32,64]
def s4_QM:List Nat:=[1,4,16,0x80]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 1 15 4 4 16 0x1111 0xffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [63]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 4 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0x3e3e3e3e3e3e3e3e
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s5_B s0_B s0_L (by decide+kernel)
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
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [63]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 4 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0x3cec3cec3cec3cec
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s6_B s4_B s4_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s6_B s1_B s1_L (by decide+kernel)
theorem s6_s_3:SliceProp true s6_R s6_T (0x5500550055005500,3,[1,2],false):=mkSlice (w:=8) s6_B s0_B s0_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5500550055005500,3,[1,2],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
 · exact s6_s_3
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s6_QM:List Nat:=[1,2,16,0x100,0x200,0x4000,0x8000]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65539,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s6s:=Packed.states g_in4 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_5:=s6s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s6h 6 7 [0x1392]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T:Nat:=0x8282828282828282
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,3,[1,2],true):=mkSlice (w:=1) s7_B s0_B s0_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],true)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,7],[0,2,3,4,5,6])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,0x80]
def s7_QM:List Nat:=[1,4,8,16,32,64]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 1 63 2 6 64 65 0xfff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [63]
set_option maxHeartbeats 0 in
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 4 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T:Nat:=0x6aca6aca6aca6aca
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3],true):=mkSlice (w:=1) s8_B s7_B s7_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f0,4,[1,0,3],false):=mkSlice (w:=4) s8_B s4_B s4_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s8_B s4_B s4_L (by decide+kernel)
def s8_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[2,1,3],true),(0xf0f0f0f0f0f0f0f0,4,[1,0,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[1,3,6,7,9,11,13,14],[0,2,4,5,8,10,12,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[2,8,64,0x80,0x200,0x800,0x2000,0x4000]
def s8_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000,0x8000]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 3 3 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (0,1))
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_5:=s8s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s8h 3 6 [18]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T:Nat:=0x1e1e1e1e1e1e1e1e
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s9_B s0_B s0_L (by decide+kernel)
def s9_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s9_s_0
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[2,4,8,16]
def s9_QM:List Nat:=[1,32,64,0x80]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 1 15 4 4 16 0x1111 0xffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [63]
set_option maxHeartbeats 0 in
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 4 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T:Nat:=0x1efa1efa1efa1efa
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s10_B s4_B s4_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s10_B s9_B s9_L (by decide+kernel)
theorem s10_s_2:SliceProp true s10_R s10_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s10_B s5_B s5_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x5555555555555555,4,[2,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
 · exact s10_s_2
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def s10_QM:List Nat:=[1,4,0x100,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (1,1) else (1,1))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_5:=s10s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s10h 2 6 [0]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T:Nat:=0xaaacaaacaaacaaac
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false):=mkSlice (w:=0) s11_B s2_B s2_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[4,8,32,0x80,0x200,0x800,0x2000,0x8000]
def s11_QM:List Nat:=[1,2,16,64,0x100,0x400,0x1000,0x4000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 4 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0xa8aca8aca8aca8ac
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
def s12_Z:List SliceD:=[]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=fun _ h=>by cases h
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,32,0x80,0x800,0x2000,0x8000]
def s12_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 3 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T:Nat:=0x1efafe101efafe10
def s13_R:List Nat:=[0,1,2,3,4]
def s13_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0x5500000055000000,3,[1,2],false):=mkSlice (w:=24) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0xff000000ff000000,4,[0,1,2],false):=mkSlice (w:=24) s13_B s9_B s9_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0x5500550055005500,4,[1,2,4],false):=mkSlice (w:=8) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_4:SliceProp true s13_R s13_T (0x3030303030303030,4,[0,3,4],true):=mkSlice (w:=4) s13_B s7_B s7_L (by decide+kernel)
theorem s13_s_5:SliceProp true s13_R s13_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_6:SliceProp true s13_R s13_T (0x5050505050505050,4,[1,3,4],true):=mkSlice (w:=4) s13_B s7_B s7_L (by decide+kernel)
theorem s13_s_7:SliceProp true s13_R s13_T (0x555500005555,3,[3,2,1],false):=mkSlice (w:=0) s13_B s2_B s2_L (by decide+kernel)
theorem s13_s_8:SliceProp true s13_R s13_T (0x4040404040404040,3,[3,4],false):=mkSlice (w:=6) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_9:SliceProp true s13_R s13_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s13_B s10_B s10_L (by decide+kernel)
theorem s13_s_10:SliceProp true s13_R s13_T (0x2222222222222222,4,[3,4,2],false):=mkSlice (w:=1) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_11:SliceProp true s13_R s13_T (0x3333333333333333,7,[2,0,3,4],false):=mkSlice (w:=0) s13_B s3_B s3_L (by decide+kernel)
theorem s13_s_12:SliceProp true s13_R s13_T (0xcccccccccccccccc,6,[0,3,4,2],false):=mkSlice (w:=2) s13_B s6_B s6_L (by decide+kernel)
theorem s13_s_13:SliceProp true s13_R s13_T (0xcccc0000cccc0000,4,[0,2,3],false):=mkSlice (w:=18) s13_B s5_B s5_L (by decide+kernel)
theorem s13_s_14:SliceProp true s13_R s13_T (0x5555555555555555,6,[2,3,1,4],false):=mkSlice (w:=0) s13_B s8_B s8_L (by decide+kernel)
theorem s13_s_15:SliceProp true s13_R s13_T (0xff00ff00ff00ff,4,[4,2,0,1],false):=mkSlice (w:=0) s13_B s12_B s12_L (by decide+kernel)
theorem s13_s_16:SliceProp true s13_R s13_T (0xffff0000ffff,4,[3,2,0,1],false):=mkSlice (w:=0) s13_B s11_B s11_L (by decide+kernel)
theorem s13_s_17:SliceProp true s13_R s13_T (0x33003300330033,3,[4,2,0],false):=mkSlice (w:=0) s13_B s2_B s2_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0x5500000055000000,3,[1,2],false),(0xff000000ff000000,4,[0,1,2],false),(0x5500550055005500,4,[1,2,4],false),(0x3030303030303030,4,[0,3,4],true),(0x3300330033003300,4,[0,2,4],false),(0x5050505050505050,4,[1,3,4],true),(0x555500005555,3,[3,2,1],false),(0x4040404040404040,3,[3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x2222222222222222,4,[3,4,2],false),(0x3333333333333333,7,[2,0,3,4],false),(0xcccccccccccccccc,6,[0,3,4,2],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0x5555555555555555,6,[2,3,1,4],false),(0xff00ff00ff00ff,4,[4,2,0,1],false),(0xffff0000ffff,4,[3,2,0,1],false),(0x33003300330033,3,[4,2,0],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
 · exact s13_s_2
 · exact s13_s_3
 · exact s13_s_4
 · exact s13_s_5
 · exact s13_s_6
 · exact s13_s_7
 · exact s13_s_8
 · exact s13_s_9
 · exact s13_s_10
 · exact s13_s_11
 · exact s13_s_12
 · exact s13_s_13
 · exact s13_s_14
 · exact s13_s_15
 · exact s13_s_16
 · exact s13_s_17
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[(0,0,2)]),(11,[(0,0,3)]),(12,[]),(11,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[4,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27,28],[0,1,2,3,5,6,7,8,16,18,24,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[16,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000]
def s13_QM:List Nat:=[1,2,4,8,32,64,0x80,0x100,0x10000,0x40000,0x1000000,0x20000000,0x40000000,0x80000000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 20 20 0x3fff 18 14 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65540,6) else (20,6)) else (21,5)) else (bif bt v 4 then (12,5) else (2,5))) else (bif bt v 3 then (65544,4) else (65539,4))) else (bif bt v 2 then (bif bt v 3 then (65538,4) else (65537,4)) else (65542,3))) else (bif bt v 1 then (bif bt v 2 then (65541,3) else (1,3)) else (0,2)))
def s13s:=Packed.states g_in5 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_4:=s13s 1 [0xc815e7f67d9]
set_option maxHeartbeats 0 in
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 23 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide+kernel)
def s13_x_4:=toC256 s13_d_4
set_option maxHeartbeats 0 in
theorem s13_n_4:1=s13_d_4.length:=rfl
def s13_d_5:=s13s 6 [0x2c6221e7f65f7b3913960a181a215e7f1]
set_option maxHeartbeats 0 in
theorem s13_l_5:LevelN true s13_T 5 s13_d_5:=levelStep_fast (nl:=1) (nx:=s13_x_4) (s13h 9 23 [0x3e06559974]) s13_cfg s13_l_4 s13_n_4 rfl (by decide+kernel)
def s13_x_5:=toC256 s13_d_5
set_option maxHeartbeats 0 in
theorem s13_n_5:6=s13_d_5.length:=rfl
def s13_d_6:=s13s 23 [0x5010f2e3f61113ee300b15fbbe9fe0c03451c0d135143fd1fb040d10a75bbbf903ca8fd810c0d14dd82068aec2953e20c0af79]
set_option maxHeartbeats 0 in
theorem s13_l_6:LevelN true s13_T 6 s13_d_6:=levelStep_fast (nl:=6) (nx:=s13_x_5) (s13h 79 23 [0x11421a061e560d14423121703c1f4f31f1e044a2f03e625cfa2a7863077e16fc3c1a20890b1e878b4b0b]) s13_cfg s13_l_5 s13_n_5 rfl (by decide+kernel)
def s13_x_6:=toC256 s13_d_6
set_option maxHeartbeats 0 in
theorem s13_n_6:23=s13_d_6.length:=rfl
def s13_d_7:=s13s 14 [0x11006b80f70c00ad8780300d1014a09f47c014e061f857bb]
set_option maxHeartbeats 0 in
theorem s13_l_7:LevelN true s13_T 7 s13_d_7:=levelStep_fast (nl:=23) (nx:=s13_x_6) (s13h 137 23 [0x584a5448d941c2079c8f43452132ea0b7fc498e58b9e8e8c3e46d781232771968ba0c141c4182789870b10a931415a57cd00e6c0914318c9c7a56561a172095cb05b4c05ca8508b38b4ca2e]) s13_cfg s13_l_6 s13_n_6 rfl (by decide+kernel)
def s13_x_7:=toC256 s13_d_7
set_option maxHeartbeats 0 in
theorem s13_n_7:14=s13_d_7.length:=rfl
def s13_d_8:=s13s 1 [0xff]
set_option maxHeartbeats 0 in
theorem s13_l_8:LevelN true s13_T 8 s13_d_8:=levelStep_fast (nl:=14) (nx:=s13_x_7) (s13h 14 23 [0x5b16ed2deed32ae]) s13_cfg s13_l_7 s13_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 9 := lowSearch s13_B s13_l_8 (by decide +kernel)

def s14_T:Nat:=0x8890889088908890
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xff00ff00ff00ff,4,[2,0,1],false):=mkSlice (w:=0) s14_B s7_B s7_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,4,[3,0,1],true):=mkSlice (w:=4) s14_B s5_B s5_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xff00ff00ff00ff,4,[2,0,1],false),(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[4,7,11,15],[0,1,2,3,5,6,8,9,10,12,13,14])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[16,0x80,0x800,0x8000]
def s14_QM:List Nat:=[1,2,4,8,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 2 2 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65541,4) else (65537,4)) else (65540,3)) else (65544,2)) else (0,1))
def s14s:=Packed.states g_in4 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 5 [0x11c8f3ff2e3b23c5245c2bc139]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 5 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
def s14_x_3:=toC256 s14_d_3
set_option maxHeartbeats 0 in
theorem s14_n_3:5=s14_d_3.length:=rfl
def s14_d_4:=s14s 4 [0xa01f00af009f]
set_option maxHeartbeats 0 in
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nl:=5) (nx:=s14_x_3) (s14h 8 5 [0x220f7]) s14_cfg s14_l_3 s14_n_3 rfl (by decide+kernel)
def s14_x_4:=toC256 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4:4=s14_d_4.length:=rfl
def s14_d_5:=s14s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s14_l_5:LevelN true s14_T 5 s14_d_5:=levelStep_fast (nl:=4) (nx:=s14_x_4) (s14h 4 5 [0x65]) s14_cfg s14_l_4 s14_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T:Nat:=0x6eee6eee6eee6eee
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s15_B s1_B s1_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def s15_QM:List Nat:=[1,16,0x100,0x1000,0x8000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in4 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_4:=s15s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 4 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T:Nat:=0xeefaeefaeefaeefa
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
def s16_Z:List SliceD:=[]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=fun _ h=>by cases h
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide+kernel)
def s16_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s16_QM:List Nat:=[1,4,0x100,0x1000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 3 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T:Nat:=0x1efefeba1efefeba
def s17_R:List Nat:=[0,1,2,3,4]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0x3300000033000000,3,[0,2],false):=mkSlice (w:=24) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0x4040404040404040,3,[3,4],false):=mkSlice (w:=6) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_2:SliceProp true s17_R s17_T (0x5500000055000000,3,[1,2],false):=mkSlice (w:=24) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_3:SliceProp true s17_R s17_T (0xff000000ff000000,4,[0,1,2],false):=mkSlice (w:=24) s17_B s9_B s9_L (by decide+kernel)
theorem s17_s_4:SliceProp true s17_R s17_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_5:SliceProp true s17_R s17_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_6:SliceProp true s17_R s17_T (0x4444444444444444,4,[3,4,2],false):=mkSlice (w:=2) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_7:SliceProp true s17_R s17_T (0x5500550055005500,4,[1,2,4],false):=mkSlice (w:=8) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_8:SliceProp true s17_R s17_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4],false):=mkSlice (w:=6) s17_B s5_B s5_L (by decide+kernel)
theorem s17_s_9:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,6,[3,4,1,0],true):=mkSlice (w:=4) s17_B s14_B s14_L (by decide+kernel)
theorem s17_s_10:SliceProp true s17_R s17_T (0x3333000033330000,4,[0,2,3],false):=mkSlice (w:=16) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_11:SliceProp true s17_R s17_T (0x55005500550055,3,[4,2,1],false):=mkSlice (w:=0) s17_B s2_B s2_L (by decide+kernel)
theorem s17_s_12:SliceProp true s17_R s17_T (0x5555555555555555,7,[2,1,3,4],false):=mkSlice (w:=0) s17_B s3_B s3_L (by decide+kernel)
theorem s17_s_13:SliceProp true s17_R s17_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s17_B s15_B s15_L (by decide+kernel)
theorem s17_s_14:SliceProp true s17_R s17_T (0x555500005555,3,[3,2,1],false):=mkSlice (w:=0) s17_B s2_B s2_L (by decide+kernel)
theorem s17_s_15:SliceProp true s17_R s17_T (0xff00ff00ff00ff,4,[0,4,2,1],false):=mkSlice (w:=0) s17_B s16_B s16_L (by decide+kernel)
theorem s17_s_16:SliceProp true s17_R s17_T (0xffff0000ffff,4,[0,3,2,1],false):=mkSlice (w:=0) s17_B s16_B s16_L (by decide+kernel)
def s17_Z:List SliceD:=[(0x3300000033000000,3,[0,2],false),(0x4040404040404040,3,[3,4],false),(0x5500000055000000,3,[1,2],false),(0xff000000ff000000,4,[0,1,2],false),(0x5555000055550000,4,[1,2,3],false),(0x3300330033003300,4,[0,2,4],false),(0x4444444444444444,4,[3,4,2],false),(0x5500550055005500,4,[1,2,4],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[3,4,1,0],true),(0x3333000033330000,4,[0,2,3],false),(0x55005500550055,3,[4,2,1],false),(0x5555555555555555,7,[2,1,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0x555500005555,3,[3,2,1],false),(0xff00ff00ff00ff,4,[0,4,2,1],false),(0xffff0000ffff,4,[0,3,2,1],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s17_s_0
 · exact s17_s_1
 · exact s17_s_2
 · exact s17_s_3
 · exact s17_s_4
 · exact s17_s_5
 · exact s17_s_6
 · exact s17_s_7
 · exact s17_s_8
 · exact s17_s_9
 · exact s17_s_10
 · exact s17_s_11
 · exact s17_s_12
 · exact s17_s_13
 · exact s17_s_14
 · exact s17_s_15
 · exact s17_s_16
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[(0,1,2)]),(13,[]),(12,[(0,1,3)]),(14,[]),(12,[(0,0,2)]),(12,[(0,0,3)]),(12,[]),(15,[]),(9,[(1,0,1)]),(16,[]),(9,[(3,0,1)]),(9,[(2,0,1)])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27,28],[0,2,6,8,16,24,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,8,16,32,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000]
def s17_QM:List Nat:=[1,4,64,0x100,0x10000,0x1000000,0x20000000,0x40000000,0x80000000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 24 24 0x1ff 23 9 0x200 (ofL [0x40201008040201,0x201008040201008,0x8040201008040,0x40201]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffff]) s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65540,6) else (18,6)) else (65542,5)) else (bif bt v 4 then (65539,5) else (22,5))) else (bif bt v 3 then (bif bt v 4 then (12,5) else (2,5)) else (65544,4))) else (bif bt v 2 then (bif bt v 3 then (65538,4) else (65537,4)) else (65541,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s17s:=Packed.states g_in5 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_5:=s17s 5 [0x5d67fa87b02ea01bcda7a1a26d4017997d]
set_option maxHeartbeats 0 in
theorem s17_l_5:LevelN true s17_T 5 s17_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s17h 20 27 [0x1ca07c347c83086984]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide+kernel)
def s17_x_5:=toC256 s17_d_5
set_option maxHeartbeats 0 in
theorem s17_n_5:5=s17_d_5.length:=rfl
def s17_d_6:=s17s 33 [0x14043d287a31f97586ba1f110bad827dc601629fa02a175868abdc0d135143fd1fb05054fbeea067ef421e7c5ec1927cd54fd00c7a1a3495efb9059fbce82ef0f86884eabc824fd0047ac1034562dcbb41a9bf]
set_option maxHeartbeats 0 in
theorem s17_l_6:LevelN true s17_T 6 s17_d_6:=levelStep_fast (nl:=5) (nx:=s17_x_5) (s17h 112 27 [0x222024392b9110452047242e5aee1e872072b91104620439043ec6838a1c8b49b4023a28b855be592d26d008e8ab162af0967f4]) s17_cfg s17_l_5 s17_n_5 rfl (by decide+kernel)
def s17_x_6:=toC256 s17_d_6
set_option maxHeartbeats 0 in
theorem s17_n_6:33=s17_d_6.length:=rfl
def s17_d_7:=s17s 18 [0x88101417580d70f52180780344220a0a1e9c321e0520d804e858093f]
set_option maxHeartbeats 0 in
theorem s17_l_7:LevelN true s17_T 7 s17_d_7:=levelStep_fast (nl:=33) (nx:=s17_x_6) (s17h 140 27 [0x109291392522124a458929412223646141884dbd4d18abf6147de111b23b91ca720e988bf6146de1a28b38dc47f8640a157fe28b38dc47f8640a7914c14b4]) s17_cfg s17_l_6 s17_n_6 rfl (by decide+kernel)
def s17_x_7:=toC256 s17_d_7
set_option maxHeartbeats 0 in
theorem s17_n_7:18=s17_d_7.length:=rfl
def s17_d_8:=s17s 1 [0xff]
set_option maxHeartbeats 0 in
theorem s17_l_8:LevelN true s17_T 8 s17_d_8:=levelStep_fast (nl:=18) (nx:=s17_x_7) (s17h 12 27 [0x533333333daa9]) s17_cfg s17_l_7 s17_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def s18_T:Nat:=0x9990999099909990
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xff00ff00ff00ff,4,[2,0,1],false):=mkSlice (w:=0) s18_B s7_B s7_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xff00ff00ff00ff,4,[2,0,1],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[4,7,8,11,12,15],[0,1,2,3,5,6,9,10,13,14])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[16,0x80,0x100,0x800,0x1000,0x8000]
def s18_QM:List Nat:=[1,2,4,8,32,64,0x200,0x400,0x2000,0x4000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_4:=s18s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s18_l_4:LevelN true s18_T 4 s18_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 4 [0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T:Nat:=0x2e002e002e002e
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
def s19_Z:List SliceD:=[]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=fun _ h=>by cases h
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide+kernel)
def s19_PM:List Nat:=[2,4,8,32]
def s19_QM:List Nat:=[1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in4 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 3 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T:Nat:=0x8383870083838700
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xaa00aa00aa00aa,4,[4,1,2],false):=mkSlice (w:=1) s20_B s7_B s7_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xcccc0000cccc,4,[3,0,2],false):=mkSlice (w:=2) s20_B s7_B s7_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0xaaaa0000aaaa,4,[3,1,2],false):=mkSlice (w:=1) s20_B s7_B s7_L (by decide+kernel)
theorem s20_s_3:SliceProp true s20_R s20_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s20_B s14_B s14_L (by decide+kernel)
theorem s20_s_4:SliceProp true s20_R s20_T (0xff000000ff000000,4,[1,2,0],true):=mkSlice (w:=24) s20_B s1_B s1_L (by decide+kernel)
theorem s20_s_5:SliceProp true s20_R s20_T (0x5555555555555555,4,[3,4,1,2],false):=mkSlice (w:=0) s20_B s19_B s19_L (by decide+kernel)
theorem s20_s_6:SliceProp true s20_R s20_T (0xff00ff00ff00ff00,6,[4,2,1,0],true):=mkSlice (w:=8) s20_B s6_B s6_L (by decide+kernel)
theorem s20_s_7:SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false):=mkSlice (w:=1) s20_B s18_B s18_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xaa00aa00aa00aa,4,[4,1,2],false),(0xcccc0000cccc,4,[3,0,2],false),(0xaaaa0000aaaa,4,[3,1,2],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xff000000ff000000,4,[1,2,0],true),(0x5555555555555555,4,[3,4,1,2],false),(0xff00ff00ff00ff00,6,[4,2,1,0],true),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
 · exact s20_s_3
 · exact s20_s_4
 · exact s20_s_5
 · exact s20_s_6
 · exact s20_s_7
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(3,[(0,0,1)]),(3,[(2,0,1)]),(7,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[8,9,10,15,16,17,23,24,25,31],[0,1,2,3,4,5,6,7,11,12,13,14,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[0x100,0x200,0x400,0x8000,0x10000,0x20000,0x800000,0x1000000,0x2000000,0x80000000]
def s20_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 10 10 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65540,5) else (65538,5)) else (65537,4)) else (bif bt v 3 then (8,4) else (5,4))) else (bif bt v 2 then (65541,3) else (2,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s20s:=Packed.states g_in5 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_6:=s20s 3 [0x80a5e10049bf]
set_option maxHeartbeats 0 in
theorem s20_l_6:LevelN true s20_T 6 s20_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s20h 18 13 [0x9e1861b5fc30c56b]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide+kernel)
def s20_x_6:=toC256 s20_d_6
set_option maxHeartbeats 0 in
theorem s20_n_6:3=s20_d_6.length:=rfl
def s20_d_7:=s20s 1 [0xff]
set_option maxHeartbeats 0 in
theorem s20_l_7:LevelN true s20_T 7 s20_d_7:=levelStep_fast (nl:=3) (nx:=s20_x_6) (s20h 16 13 [0x781e95b124e39]) s20_cfg s20_l_6 s20_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T:Nat:=0xeacaeacaeacaeaca
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
def s21_Z:List SliceD:=[]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=fun _ h=>by cases h
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide+kernel)
def s21_PM:List Nat:=[2,8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s21_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 0 0 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 3 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T:Nat:=0xeaeaefc0eaeaefc0
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,12,13),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xffff0000ffff,4,[3,1,2,0],false):=mkSlice (w:=0) s22_B s21_B s21_L (by decide+kernel)
theorem s22_s_1:SliceProp true s22_R s22_T (0x3333333333333333,4,[0,3,4,2],false):=mkSlice (w:=0) s22_B s12_B s12_L (by decide+kernel)
theorem s22_s_2:SliceProp true s22_R s22_T (0xcccccccccccccccc,4,[2,0,3,4],false):=mkSlice (w:=2) s22_B s16_B s16_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xffff0000ffff,4,[3,1,2,0],false),(0x3333333333333333,4,[0,3,4,2],false),(0xcccccccccccccccc,4,[2,0,3,4],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s22_s_0
 · exact s22_s_1
 · exact s22_s_2
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[6,7,8,9,10,11,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,2,3,4,5,12,16,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[64,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s22_QM:List Nat:=[1,2,4,8,16,32,0x1000,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 3 3 0x1fff 19 13 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (1,1))
def s22s:=Packed.states g_in5 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_5:=s22s 1 [0xff]
set_option maxHeartbeats 0 in
theorem s22_l_5:LevelN true s22_T 5 s22_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s22h 3 6 [11]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T:Nat:=0x88f088f088f088f0
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s23_B s2_B s2_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s23_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 4 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T:Nat:=0xa8a8afa0a8a8afa0
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,4,5),(1,17,19),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false):=mkSlice (w:=0) s24_B s23_B s23_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0xcccc0000cccc,3,[0,3,2],false):=mkSlice (w:=2) s24_B s2_B s2_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3,4],false):=mkSlice (w:=1) s24_B s16_B s16_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xcccc0000cccc,3,[0,3,2],false),(0xaaaaaaaaaaaaaaaa,4,[2,1,3,4],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[5,7,8,9,10,11,13,15,19,21,23,27,29,31],[0,1,2,3,4,6,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[32,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def s24_QM:List Nat:=[1,2,4,8,16,64,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 3 3 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (1,1) else (0,1))
def s24s:=Packed.states g_in5 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_5:=s24s 1 [0xff]
set_option maxHeartbeats 0 in
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s24h 5 6 [5]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T:Nat:=0x802a802a802a802a
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,1,9)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,4,[3,1,2],true):=mkSlice (w:=1) s25_B s4_B s4_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[3,1,2],true)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,15],[0,2,4,6,7,8,9,10,11,12,13,14])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,32,0x8000]
def s25_QM:List Nat:=[1,4,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_4:=s25s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 4 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T:Nat:=0x3efe3efe3efe3efe
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s26_B s5_B s5_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def s26_QM:List Nat:=[1,0x100,0x4000,0x8000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_4:=s26s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 4 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T:Nat:=0x800a800a800a800a
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,13,15),(2,1,5),(3,1,9)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s27_B s7_B s7_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s27_s_0
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,3,15],[0,2,4,5,6,7,8,9,10,11,12,13,14])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[2,8,0x8000]
def s27_QM:List Nat:=[1,4,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 1 1 0x1fff 3 13 0x2000 0x4002001 0x7fffffffff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in4 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_4:=s27s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s27_l_4:LevelN true s27_T 4 s27_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 4 [0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T:Nat:=0x2e2e2e2e2e2e2e2e
def s28_R:List Nat:=[0,1,2]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
def s28_Z:List SliceD:=[]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=fun _ h=>by cases h
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide+kernel)
def s28_PM:List Nat:=[2,4,8,32]
def s28_QM:List Nat:=[1,16,64,0x80]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 0 0 15 4 4 16 0x1111 0xffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s28s:=Packed.states g_in3 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_2:=s28s 1 [63]
set_option maxHeartbeats 0 in
theorem s28_l_2:LevelN true s28_T 2 s28_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 3 [0]) s28_cfg (LevelN_nil true s28_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 3 := lowSearch s28_B s28_l_2 (by decide +kernel)

def s29_T:Nat:=0x88b888b888b888b8
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s29_B s28_B s28_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s29_s_0
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[8,16,32,0x80,0x800,0x8000]
def s29_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s29s:=Packed.states g_in4 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 1 [0x7f]
set_option maxHeartbeats 0 in
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 4 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def stop_T:Nat:=0x777affcac8cac8ca
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,36,52),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xcc000000000000,3,[0,2],false):=mkSlice (w:=50) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0xc0c000000000000,3,[0,3],false):=mkSlice (w:=50) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0xc0c0c0c00000000,4,[0,3,4],false):=mkSlice (w:=34) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0xa000a000000000,3,[1,4],false):=mkSlice (w:=37) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0xc0000000c000000,3,[0,5],false):=mkSlice (w:=26) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xa0000000a0000000,3,[1,5],false):=mkSlice (w:=29) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xa0000000a000000,3,[1,5],false):=mkSlice (w:=25) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,6,[3,1,5,4],false):=mkSlice (w:=5) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xf000f000000000,4,[1,4,0],false):=mkSlice (w:=36) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0xa0a0a0a000000000,4,[3,1,4],false):=mkSlice (w:=37) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[1,4,2,3],true):=mkSlice (w:=33) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xff000000ff000000,6,[2,5,1,0],false):=mkSlice (w:=24) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0xcccc0000cccc0000,6,[2,3,0,5],false):=mkSlice (w:=18) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xc000c000c000c00,4,[0,5,4],false):=mkSlice (w:=10) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xa000a000a000a000,4,[1,5,4],false):=mkSlice (w:=13) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xa000a000a000a00,4,[1,5,4],false):=mkSlice (w:=9) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xa0a00000a0a0000,4,[3,1,5],true):=mkSlice (w:=17) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xa0000000a00000,3,[1,5],false):=mkSlice (w:=21) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0x222200002222,3,[2,3,5],true):=mkSlice (w:=1) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xf0000000f0000000,4,[1,5,0],false):=mkSlice (w:=28) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0x30300000303,3,[5,0,3],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xcc000000cc000000,4,[2,0,5],false):=mkSlice (w:=26) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xf0f000000000000,4,[0,3,1],false):=mkSlice (w:=48) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xf0f00000f0f0000,6,[0,5,3,1],false):=mkSlice (w:=16) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xff00ff00000000,7,[0,2,1,4],false):=mkSlice (w:=32) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xffff0000ffff,6,[1,5,3,0,2],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xcccc000000000000,4,[2,3,0],false):=mkSlice (w:=50) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xaa000000aa0000,4,[2,1,5],true):=mkSlice (w:=17) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0x3333333333333333,6,[5,4,3,0,2],false):=mkSlice (w:=0) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xa000a000a000a0,4,[1,4,5],false):=mkSlice (w:=5) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,5,[3,4,1,5],true):=mkSlice (w:=1) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xffff,4,[1,0,2,3],false):=mkSlice (w:=0) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,5,[2,0,5,4],false):=mkSlice (w:=10) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xaa00aa00000000,4,[2,1,4],true):=mkSlice (w:=33) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0x33003300000000,3,[4,0,2],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xff000000ff0000,7,[0,2,1,5],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0x333300003333,4,[5,3,0,2],false):=mkSlice (w:=0) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,5,[2,4,5,1],true):=mkSlice (w:=1) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xcc00cc00cc00cc,5,[0,2,4,5],false):=mkSlice (w:=2) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0xf0000000f000000,4,[5,0,1],false):=mkSlice (w:=24) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0xff,3,[1,0,2],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[4,5,1,2,3],true):=mkSlice (w:=1) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0xff00000000,3,[1,0,2],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xff00ff,3,[1,0,2],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0xf0f00000f0f,4,[0,5,3,1],false):=mkSlice (w:=0) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0x33000000330000,3,[5,0,2],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0xaaaa0000aaaa,4,[2,3,5,1],true):=mkSlice (w:=1) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0x3333333300000000,4,[3,4,0,2],false):=mkSlice (w:=32) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0x303000003030000,3,[5,0,3],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0x33003300330033,4,[4,5,0,2],false):=mkSlice (w:=0) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xffffffff00000000,9,[3,2,0,1,4],false):=mkSlice (w:=32) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0xffff0000ffff0000,9,[2,3,0,5,1],false):=mkSlice (w:=16) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0x3333000033330000,4,[5,0,2,3],false):=mkSlice (w:=16) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0xffff00000000,4,[3,1,0,2],false):=mkSlice (w:=32) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0xffff0000,4,[1,0,2,3],false):=mkSlice (w:=16) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0xff0000,3,[1,0,2],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xcc000000000000,3,[0,2],false),(0xc0c000000000000,3,[0,3],false),(0xc0c0c0c00000000,4,[0,3,4],false),(0xa000a000000000,3,[1,4],false),(0xc0000000c000000,3,[0,5],false),(0xa0000000a0000000,3,[1,5],false),(0xa0000000a000000,3,[1,5],false),(0xa0a0a0a0a0a0a0a0,6,[3,1,5,4],false),(0xf000f000000000,4,[1,4,0],false),(0xa0a0a0a000000000,4,[3,1,4],false),(0xaaaaaaaa00000000,6,[1,4,2,3],true),(0xff000000ff000000,6,[2,5,1,0],false),(0xcccc0000cccc0000,6,[2,3,0,5],false),(0xc000c000c000c00,4,[0,5,4],false),(0xa000a000a000a000,4,[1,5,4],false),(0xa000a000a000a00,4,[1,5,4],false),(0xa0a00000a0a0000,4,[3,1,5],true),(0xa0000000a00000,3,[1,5],false),(0x222200002222,3,[2,3,5],true),(0xf0000000f0000000,4,[1,5,0],false),(0x30300000303,3,[5,0,3],false),(0xcc000000cc000000,4,[2,0,5],false),(0xf0f000000000000,4,[0,3,1],false),(0xf0f00000f0f0000,6,[0,5,3,1],false),(0xff00ff00000000,7,[0,2,1,4],false),(0xffff0000ffff,6,[1,5,3,0,2],false),(0xcccc000000000000,4,[2,3,0],false),(0xaa000000aa0000,4,[2,1,5],true),(0x3333333333333333,6,[5,4,3,0,2],false),(0xa000a000a000a0,4,[1,4,5],false),(0xa0a0a0a0a0a0a0a,5,[3,4,1,5],true),(0xffff,4,[1,0,2,3],false),(0xcc00cc00cc00cc00,5,[2,0,5,4],false),(0xaa00aa00000000,4,[2,1,4],true),(0x33003300000000,3,[4,0,2],false),(0xff000000ff0000,7,[0,2,1,5],false),(0x333300003333,4,[5,3,0,2],false),(0xaa00aa00aa00aa,5,[2,4,5,1],true),(0xcc00cc00cc00cc,5,[0,2,4,5],false),(0xf0000000f000000,4,[5,0,1],false),(0xff,3,[1,0,2],false),(0xaaaaaaaaaaaaaaaa,8,[4,5,1,2,3],true),(0xff00000000,3,[1,0,2],false),(0xff00ff,3,[1,0,2],false),(0xf0f00000f0f,4,[0,5,3,1],false),(0x33000000330000,3,[5,0,2],false),(0xaaaa0000aaaa,4,[2,3,5,1],true),(0x3333333300000000,4,[3,4,0,2],false),(0x303000003030000,3,[5,0,3],false),(0x33003300330033,4,[4,5,0,2],false),(0xffffffff00000000,9,[3,2,0,1,4],false),(0xffff0000ffff0000,9,[2,3,0,5,1],false),(0x3333000033330000,4,[5,0,2,3],false),(0xffff00000000,4,[3,1,0,2],false),(0xffff0000,4,[1,0,2,3],false),(0xff0000,3,[1,0,2],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(24,[(0,0,2)]),(32,[]),(33,[]),(34,[]),(24,[(0,1,2)]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(35,[(0,0,2)]),(24,[(0,1,3)]),(42,[]),(43,[]),(41,[(2,0,2)]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(10,[(3,0,1)]),(24,[(0,0,3)]),(49,[]),(41,[(0,0,2)]),(35,[(0,1,2)]),(24,[(2,1,2)]),(50,[(0,2,3)]),(51,[(0,2,4)]),(10,[(0,0,1)]),(35,[(0,1,3)]),(35,[(0,0,3)]),(10,[(2,0,1)]),(50,[(3,1,2)]),(51,[(3,0,2)]),(50,[(2,1,3),(3,5,2)]),(51,[(0,2,3),(0,5,4)]),(50,[(0,2,4)]),(41,[(2,3,4)]),(51,[(0,2,4),(3,5,3)]),(10,[(1,0,1)]),(50,[(0,1,3)]),(50,[(0,2,3),(0,5,4)]),(51,[(1,0,2),(0,5,4)]),(50,[(3,1,2),(0,2,3)]),(51,[(1,0,2)]),(52,[]),(50,[(0,1,3),(3,5,2)]),(24,[(2,1,3)]),(50,[(0,2,4),(3,5,3)]),(51,[(0,2,3)]),(50,[(0,2,3),(3,5,4)]),(50,[]),(50,[(0,1,3),(1,5,0)]),(51,[]),(50,[(2,1,3)]),(51,[(3,0,2),(0,2,4)]),(50,[(3,1,3)]),(50,[(0,2,3),(2,1,3)]),(50,[(0,3,4)]),(50,[(2,2,3)]),(35,[(2,1,2)]),(50,[(0,1,4),(1,5,0)]),(50,[(0,1,4)]),(51,[(3,0,4)]),(50,[(3,3,4),(3,5,2)]),(50,[(3,1,2),(3,5,3)]),(53,[]),(51,[(0,3,4)]),(51,[(3,2,4)]),(50,[(0,1,4),(3,5,2)]),(50,[(3,3,4)]),(50,[(1,1,3)]),(51,[(3,2,3)]),(54,[]),(51,[(3,2,3),(3,5,4)]),(50,[(0,1,2)]),(51,[(0,2,4),(1,0,2)]),(55,[]),(50,[(0,2,4),(3,3,4)]),(50,[(1,1,3),(0,5,4)]),(50,[(3,1,4)]),(50,[(0,2,4),(3,1,2)]),(50,[(3,1,2),(3,5,4)]),(51,[(0,2,3),(3,5,4)]),(51,[(1,0,1)]),(50,[(0,2,4),(0,1,4),(1,6,0)]),(50,[(2,1,4),(3,5,2)]),(51,[(3,0,3)]),(50,[(2,3,4)]),(50,[(0,2,3),(0,1,3)]),(51,[(0,2,3),(3,0,2)]),(50,[(0,2,4),(1,3,4)]),(50,[(2,2,4)]),(50,[(1,3,4)]),(50,[(2,1,4)]),(50,[(1,1,4)]),(51,[(0,2,4),(1,0,1)]),(50,[(0,2,4),(2,1,4)]),(50,[(0,2,4),(0,1,4)]),(50,[(0,2,3),(1,3,4)]),(51,[(0,2,4),(0,2,3)]),(50,[(2,3,4),(3,5,2)]),(50,[(1,1,3),(2,5,4)]),(24,[(0,1,3),(3,4,2)]),(51,[(3,3,4)]),(51,[(3,2,4),(3,5,3)]),(51,[(0,2,3),(1,0,2)]),(51,[(2,2,3)]),(50,[(0,2,3),(0,5,4),(1,3,4)]),(51,[(1,2,0),(0,4,5),(3,6,3)]),(50,[(1,3,4),(0,5,2)]),(51,[(0,2,3),(1,0,1)]),(50,[(0,2,3),(2,3,4)]),(51,[(1,0,2),(0,5,3)]),(50,[(1,3,4),(0,3,4)]),(51,[(3,3,4),(3,5,2)]),(51,[(1,0,3)]),(35,[(0,1,3),(3,4,2)]),(51,[(1,2,0),(0,4,5),(1,0,1)]),(35,[(2,1,3)]),(50,[(0,1,4),(1,5,0),(2,2,6)]),(51,[(1,0,2),(1,0,1)]),(51,[(0,2,4),(3,5,3),(2,4,3)]),(51,[(3,3,4),(0,2,4)]),(51,[(1,2,3)]),(50,[(0,3,1),(1,5,0),(2,2,6)]),(50,[(0,2,3),(0,3,1),(1,6,0)]),(10,[(3,0,1),(3,4,2)]),(51,[(1,2,0),(0,2,3),(1,0,1)]),(51,[(0,2,4),(1,2,0),(1,0,1)]),(24,[(0,1,2),(3,4,3)]),(51,[(1,2,0),(0,4,5),(3,6,3),(1,0,1)]),(51,[(3,0,4),(1,0,1)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[1,3,6,7,11,14,15,17,19,22,23,27,30,31,33,35,38,39,40,41,42,43,44,45,46,47,49,51,52,53,54,56,57,58,60,61,62],[0,2,4,5,8,9,10,12,13,16,18,20,21,24,25,26,28,29,32,34,36,37,48,50,55,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,8,64,0x80,0x800,0x4000,0x8000,0x20000,0x80000,0x400000,0x800000,0x8000000,0x40000000,0x80000000,0x200000000,0x800000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,4,16,32,0x100,0x200,0x400,0x1000,0x2000,0x10000,0x40000,0x100000,0x200000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x100000000,0x400000000,0x1000000000,0x2000000000,0x1000000000000,0x4000000000000,0x80000000000000,0x800000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 167 167 0x7ffffff 37 27 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (82,11) else (75,11)) else (bif bt v 10 then (71,11) else (70,11))) else (bif bt v 9 then (bif bt v 10 then (64,11) else (63,11)) else (bif bt v 10 then (62,11) else (61,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (60,11) else (58,11)) else (bif bt v 10 then (43,11) else (42,11))) else (bif bt v 9 then (72,10) else (59,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (57,10) else (56,10)) else (bif bt v 9 then (55,10) else (53,10))) else (bif bt v 8 then (bif bt v 9 then (52,10) else (51,10)) else (bif bt v 9 then (50,10) else (49,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (48,10) else (47,10)) else (bif bt v 9 then (44,10) else (37,10))) else (bif bt v 8 then (bif bt v 9 then (32,10) else (11,10)) else (54,9))) else (bif bt v 7 then (bif bt v 8 then (46,9) else (45,9)) else (bif bt v 8 then (39,9) else (33,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (41,8) else (40,8)) else (bif bt v 7 then (38,8) else (36,8))) else (bif bt v 6 then (bif bt v 7 then (35,8) else (30,8)) else (bif bt v 7 then (27,8) else (24,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (22,8) else (20,8)) else (bif bt v 7 then (19,8) else (18,8))) else (bif bt v 6 then (bif bt v 7 then (16,8) else (12,8)) else (bif bt v 7 then (6,8) else (5,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (4,8) else (3,8)) else (65544,7)) else (bif bt v 6 then (65540,7) else (34,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (31,7) else (28,7)) else (bif bt v 6 then (26,7) else (23,7))) else (bif bt v 5 then (bif bt v 6 then (21,7) else (17,7)) else (bif bt v 6 then (15,7) else (14,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (13,7) else (9,7)) else (bif bt v 6 then (8,7) else (7,7))) else (bif bt v 5 then (65542,6) else (65541,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65538,6) else (10,6)) else (65543,5)) else (bif bt v 4 then (65539,5) else (65537,5))) else (65536,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 4 [0x25523822a49327004d5c3483e00c004aa608f4e]
set_option maxHeartbeats 0 in
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nl:=0) (nx:=[]) (stoph 3 170 [54]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide+kernel)
def stop_x_3:=toC256 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3:4=stop_d_3.length:=rfl
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 167 167 4 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nl:=4) (nx:=stop_x_3) hs stop_cfg stop_l_3 stop_n_3 rfl h
def stopd4_0:=stops 40 [0xe068a89438023b582552280c5141b40d9691382091f8000ce022990cc09561040067808a7219822ab4138493064a708c823600d5d10e186fe41f40641a59308185027c828ee9c0030c0fa4e01a8105e27c0b095241801048fe0212a11e9612498364fc110971db347c82433413a04013fb40aa030809f4e80403910cd1838fb1,0xe266800454475227008fcb127133023a31a004557264e04a839837cc5a03590e73]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 42 170 [0x21821801ec9006210f00750c3c0198a3be00f0078bb54a6af00f0065]) (by decide+kernel)
def stopd4_1:=stops 7 [0x28398bfca2503d5b0a1271837f18b402121a67c068669c1099389]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 2 170 [0xfc]) (by decide+kernel)
def stop_d_4:=(stopd4_0++stopd4_1)
theorem stop_l_4:stopL4 stop_d_4:=(LA stopl4_0 stopl4_1)
def stop_x_4:=toC256 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:47=stop_d_4.length:=by decide+kernel
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 167 167 47 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=47) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x88027f62aa80c13e7e510cd45c553e2804f80850ba1013eac00304b8c04bc05b8c30a982c033619a390ed4107a236a9e2800f1154b31001860b3a7829ae8e40d800c2067d2a309fd3aa035b407800c30215382a8011ad9f03958364f807885825a0159d0a1842c60e4e128a7ad48e06ca45c34a5870012e33e7c0f3188214fc7,0x1404f843e1322153c2425c46551a00a1411f8281813e7c26442a78484b88bac34334136]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 33 170 [0x418066188641a068b8432e0aa3f41f80621850a6c3d319d32df]) (by decide+kernel)
def stopd5_1:=stops 40 [0x386c6715183041a67d19b863c5143c63e05c33413458027f607a80c13e7c8b105e2c0f0c12e6be7e03aa7141c58808f58d0099874e360d93e03c304a823e2002091f8184a93186c9c9807511011eec247a62498364f838881db745009e1214268d09758f0254d340854e890012e20a7c434b026c4a81013e7e05800972c6938d,0x3be7107d002547c360077d0fa82f145b3880ec17b8d17fa3344ee]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 54 175 [0x1e1c03d1f870cc1e70e0300cb8ccc43c618a380195f803af10f142fc43c41806419538065afdabc333]) (by decide+kernel)
def stopd5_2:=stops 40 [0xe050bb50b447883c8167e0b1811dd50da05b90c775e0e0887830273a1e7818e0800c1c29c133047ea4b0c6c278fc0630249bf4f14083c7f03181187001826cf27018c28143a860957c7c83003bec0f400951f22ee30f1db3360025d024f80ffcd160834da350143b03be7181e8012a3f05801df307c0ffca6c1069a9d4050e9f,0x6044bc146fcd0e0036de055121d03f4f14087413f2c9c0030ce09]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 63 175 [0x157817440b9380b9261817069e30c580b7205b11c300b629feeabcc016c6bf3860b016a7016a53fdc4016a6bf06a983e3f28787e1f81e1f8787]) (by decide+kernel)
def stopd5_3:=stops 40 [0x48fc8212aa08ab5840067888a73198192e5114e63304a5d4478cdc45390cc24982a5388260a2d83ca084b0d28b23e618f41c103e1b6e3401799a3e07bd8981bee3d78d0ac803a5034f80e21435478035741f1bf9093620784b1f0e944920a0f861bf907c531841ac061e12c7c0a04b546106b81e1343860c1742800cd1031387,0xe1b988014e22718a20033c045390cc10]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 121 174 [0x307a2002c081fb01864c800bc207e030c87a018444059102fce030cd40304880be380c323300300880bd380c22018240300d402c4e02fc817c40bd380bc380b0205e1572f02f0ab9785f82fc8c4b86f2e330ff5441fe164ac307fbdc3f0fd47e5302e8817640bb205c902e4817040b7205c1d5e5]) (by decide+kernel)
def stopd5_4:=stops 40 [0x95c98324fa32a1ea0081e90f50224078a702cc121b07845b070df5165ee1cec35923d0121a0fbdcb232872f5fcc1eed19c1e528f7077b763daa878459c28f3e838b48a7b33e03c90a8aa0051ae0a0ce083e815ac1c6801670e24188ed61c028309523b6318a2836499c1048fc000670314c8e604aa43e10ce1c88a24983653b1,0x334e2c0087091151e]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 88 196 [0x4700358a1f81ca61c430a218142d3a9b3300edcb7cc159ab7c430c01d7a00e5ebca21a40188c3c0187a207803143c52df50f041a408a00181f8b8]) (by decide+kernel)
def stopd5_5:=stops 40 [0xc5e67c0834b31e98a054580050288f109161628335c06ca47190cd2d93821c00067848a7299822ae4938192e083dc322023de121b2a99002131fc244544758d20131089f233f9c0ed48e1619a2141e2bf38c86cb1dfcb64e08600033868a65b30455934e064b041e53a004263f0d11511d46d0098844f81d10b83b42b538b,0x3343b5a2c4208b078651360710a229]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 84 205 [0xa8ccd47a9e666e300300c9ee0c03a821a02f06180304350c9460184e32938f148f1e8f208c03162e003000c9d8601d428586001ac01841f8621806108ca423231806b14]) (by decide+kernel)
def stopd5_6:=stops 40 [0x1ef585f2c08950f08b30a8fc0ff9458d1869b07bdd86fb159c61a116c9437d94a8db1425969b1b0d38c3c37d55884873b2d51b45e2126c6c7e61e1a6a3452d530f291424542f924011281f38a32d0b1e5fcd0f7147948c6617b8c3e331718324361b5170d362e30f8cc5c60c91586ee28f28b8cc1708bb9f8fa0ea2a28be4f8f]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 58 211 [0xc60fc4340c2a078a210ca1f8215807e01f81f850fc401fd31387f9543f8d1ac1f9b47f9df6]) (by decide+kernel)
def stopd5_7:=stops 10 [0x11771c1ca4d5301126b88381f0789f923a0fbdffe60a4583c797f3839229878459841f9387]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 14 170 [0x18d963b1983fc1fe]) (by decide+kernel)
def stop_d_5:=(((stopd5_0++stopd5_1)++(stopd5_2++stopd5_3))++((stopd5_4++stopd5_5)++(stopd5_6++stopd5_7)))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA (LA stopl5_0 stopl5_1) (LA stopl5_2 stopl5_3)) (LA (LA stopl5_4 stopl5_5) (LA stopl5_6 stopl5_7)))
def stop_x_5:=toC256 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:290=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 167 167 290 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=290) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x3821f85c540637310991c53279868e282a651f89d47ca7c008047e1e12e3bc67ccf8063a1f2cf4031f20395eb829547524994a2f714014619323de52e01d623e47415441323e61b3851aba801c10fc2a6212a3b03af8821421f3a8051d43f39002aef8252a8ef8885525c030f20398bc06258e26642689e018e901db8fbd]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 82 170 [0x615e1330a71c37d509e57a5c58ccc019754f7a8b7bd45854f7be8e1b773bcef37800ca61ac29b05855d5f8f7d8]) (by decide+kernel)
def stopd6_1:=stops 40 [0x61fc34bed2da02b3b1430858c049c32a869b0019c3c532f995993c3085b0bc05670f10b34c2f0159c7442c230f405671d10b33d0c3071f594529786ac32027194e3000a62e7115c3087075cb4c004bb07ce34b8211f7350d960e1a9b8014e2e23ea75002011fa1c304ba4ce0044a3f8aa0b82087c3a800ce2e299bcc1d28fd7,0x216e1dac2021fa1a216a9d002]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 71 172 [0x1e1e018018865043afef00ebfef37ef10ebf0030434e1be1f42dbfb54b7f37a60c086418065bfb055b05bf898078a13efaff77eef]) (by decide+kernel)
def stopd6_2:=stops 40 [0x3030dae8063e40231e8063b11ae8618cea11830285aea808556cbc43f861813e7c0bf421421f3abe1a2d926b88213479835b54f400a11f0f94ba2f86190ad27154c0269e49697c23065a6ba20610a81fac20b1f81e21639b5009b160040509f81c68f0423ee5a1b2c1c332f0029a3eb08fb1b43347bf1a21669900ac1220938f,0xc762]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 87 177 [0x22f97c003117ca37e37e228ccfc3c37ad530f0fd98074c287f7b3a6078cddc3e9f7c0677956fc3c395eaa53c0196fe2f29bab2f0df16fe661e52dfd515784f6]) (by decide+kernel)
def stopd6_3:=stops 40 [0x3a1863a54006eb8c928a81127abc801c3d27c3a3c61b287e2d65ea1879c61f3960246763c687e186401c9c6aa4a8be32d2ea8661a53ef9d00c7ca0465d00c7430c1033eea4fe1fc30c0a13e3a80523047c1f24d62084a3cc1ada4f41090f80229752145f50d64c2cd08b6d435930c9a0030c849caa6127800ccd040010a68f9f,0x45dc]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 102 180 [0xc387aa637ac3ffa7806240074236fd17cbe00622f9403c5dffc161e81fa7a0061fd302a0fa61f0fa215f0fe9bb8781c3f1b2fc72985f0986b154c53d69e4c03a81c0fc122d7e1c]) (by decide+kernel)
def stopd6_4:=stops 40 [0x4e1e11a00e3a1860b39f8ca11a25518d3a01479b29062f7ce8063e4071587aa0014c8e4e36f8a1ddf3a007ad87c285530a094d86d07587a0da8020cb0b8d2aa61404fb003830d856b1f11f2bd0491a6c7047a40036543e17a196d1ca878b0d3c64415c16d70efc58f191197050563a26a09d3201c38e87c8461e80135043939b,3]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 40 184 [0x19643d5fa386ebd0007dfb589e3afcbd12afcd97bebcd87efd5e5703ee]) (by decide+kernel)
def stopd6_5:=stops 40 [0x1c9614293b1118c1530d9861e146a00156c742b507d538a0034d8654cece11f48c5c398dbcf90797e00365038e83da87c028f744185ea9c5001a6cd25daa7140071954c726cee3aa9c5001a6c215daa7140071954c72f0e7e54038d0735a8c1854ba800c3859d38f]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 113 185 [0x3aef36abc034f81c0b1c49f160d91875f8729de18621871640ebf0e536ee1bc8aae57d7e11fe0f4afa86cd61b5ac0d9acd66f5eb8e0061aea087acd87a1061aea6a89c421e0a14]) (by decide+kernel)
def stopd6_6:=stops 40 [0x54f140278c850b42027d604b8c68eaa6d90021c3425c45d16d54f14027a8850b40027d6aaa9ce20040c3f8297db328b8bb084b8c6831b4ab2928a81127b2c92bb0c14731b7c743e606c41f636f9d08763f7187980b0bfd4d8e16f53a014a507c38d9d19198106a54c90c0815282c38f9b]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 125 193 [0x88380cb83e0300e43c506510e8300c28780782a06b832e40f8310d4325197286149c6b432e04e9c00d61df54c16a6199ba8b5ac6c1070f400e38a3fa88386ea779845195e2a81cb1f81c306bafd15fde57e6f5807]) (by decide+kernel)
def stopd6_7:=stops 40 [0x7812ec8d0021e1212eb1c69002091fc242552d212269b32a9b6400870d0971054b69604db2a027d45b54f143c2cb02786850b42027dc6e09734e0f54e2809170d8b6aa56c801ef047e515013ea2caa78a013c64285a1013eb025c23475536c8010e1a12e232a6d0028209527165404f843e2d80285047c140c09f3e5928504f9,0x76dcb2a9e28744880a1]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 137 200 [0x681035884ea61006d9af00da204ebc0d9380da206c10364d7819e40d5380d821e980d838c06b90af066180d723307f0c06b16601ac4987a01aa56035481a840d321f6035081a640d421f5e0691c06990580691afae0e6b660689c6cbe80d039981a243f00689033c81a0403408019e49c73019e4be019c40d8019a40a1ae386c,0xdb26af211a0]) (by decide+kernel)
def stopd6_8:=stops 40 [0x3e3b984b289e15a30f54f1402785850b42027d600c3cd7c79c304bb43c402487d0b54c5001adaa4f6218786c99f00d744047b6d23d24c1b287d100823cfa3c0108a07ce3478211f72d0d930a6c3867c1784bac70255136004123f4186095047c6300d4c436323d606caf37624981047a71c6f19b007965ba7c944f0027e08f9f,0x2812a]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 172 220 [0x3ea86c3c323b1a78d43299330f4f1886a1a511955beb15278caadf5aa200cafc5d5e6634d1bc8f4730061cc21b30e1cc9d032be3801e60f08601b8621e2b87a03c580ebc31bc018b62ad8b0f60030c0cafc61001d410cafc519c704307fccc03af20cc3c519851fc83c6194c32fc9d3b346d1cc2af1697ef0f]) (by decide+kernel)
def stopd6_9:=stops 40 [0xdf6ab041cee5aa5ac1df52f0081a3c1073b6d1df309bdb2025962f30a956ce31f0df5760839d9ea96a0ef93f00814f820e75f477c3f866825b6009fd17d40609f3e5b005e297c3345eee387c6717fce0c1b4d820d371d28762959c61ffcaec1069b3d287452b148fdb1c53e1b223ec10bb1eaa71400140939b]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 179 173 [0xf03e481f463f2dfc5e1f072f41b98407c90dcc01f043f0703dcab7d603dc87c076900ca205f9c0761032481f01d7781d640c8207b176075103d881c0c7205f1c07a103c89a3f00ef21edfc80f32078915c0ee31f96f81ea40f4207990f80f021c0f22078903c08703bc81dc42dfc2b7cc1f20dcc837301c8423fc05912e41f07,0x5e1f87e5e0704af07e007f915807f10fc1fa0e07e95ee1c0fd22ea6a84c41fad70f0fcdd59781f043d3e80fc207d90]) (by decide+kernel)
def stopd6_10:=stops 40 [0x460f0907f6042843e175f7e71b7cf1470f83e12a49b002091fc0c255f238c3081493e21c05c4009383c96cadbf2ee2a55b08904b65436dd7c11aeab6f9a0be2e609c7a25b72e3478216f69d00842c1f08354e000edb85059c36236d00409047d0f502027cf836f96c08361661afb0fa804b360025c284f83ea932cc20380938f,0xa5e21878439ba16a]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 161 256 [0x29866615f844cafcfc264d001868e0062c5a983d302187e8fd072af7a98cf1c7e8a1e2224611feb343c1f1f86d020d62a9de8364d8ebc359de3e81f1f8b003583c3df83d0c9aa8c436319066a3651b48dc4607083d5fc1959466e3b31995465af55185c9030f110a304feb39ca1e50fc10ca1edff7]) (by decide+kernel)
def stopd6_11:=stops 40 [0x143698010e0e2e279b18c08738644da603430d9864c9629acd4c09b51b10b1601b3618609b3c7c6354c500186c2f4f0709f1d85da5d00764f380e13e79bc8fba0bb44f15d1f50c303acfd554cd17430cd07eaa3c2975e3030ba943e2a984cd2c8975430ce07c7500a62a7410c3f5204da1f6c2187b8576f23ee8cf0b5dcdd]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 130 265 [0x10c309d0800ebf0b16a3be2fd5ff72fd3fbcf75aebccabc00f0b00078afc5040ff855f81c25c362433361b8fc66b2bc53c4cefca7509a7e1530c53cb1717a6a86f53a95e606633298cc]) (by decide+kernel)
def stopd6_12:=stops 40 [0x171401f44f1f258e0a9ca16fa3858eeb838221c1816366152fa3a18eeb401e98e0b398010d06186052c7d0f38a6ec1c100a36619ade34fc9800ce663d61c2c790c3e2da60108d46c31e1dd3e731c12b66054d92c031b6047ecb6a6ac36151b10b1600865b0c31b0ab1984b53089659f4e281078fc6c60427c0063de93d3]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 182 269 [0x6625acc15e15eb5815620c0304ff7461d7e40c2d7e6625acc1ee312065d5f8032fd3fdd3c10d2075e2af3d4627af00f143d1df0075f900d0af2bf1087aebf3bc58a05427857ed11a7e365fabfee5fa7f797f575eb58019efaebcc172af401edefbdd006b15f8a7ba581ff15f1caf04300c13fdd1061d18616bf14bf4ff7]) (by decide+kernel)
def stopd6_13:=stops 40 [0x78535c3060baa86696b8c0897551bf2d7001b6e555121ca7d1d17d38a1aaa23659b8a003703f550cd2ee112c75f4f153c50f24361c0082c7f051f34f519a165c0065ae2ea47e85f018175430c1373e751bf648b6305dc57cf9775204da1f6c214785da85a2f8836b5078609b5438010303cd38372185a27a059db007821cfd9,0x22408b9f83d095530f8c20d6]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 142 278 [0xaf048082527023e44f047882526746718c153c023a412834c1273811c24e8c11b284f0468ac09311fe7c687f521823a412527b824841233b57d08c122200909c024040478d07811f208e1a31808f1af46a71ae31d4047482387023640468d38c4f2fd3f074f26b59cfbcf7a808c9581193ee61f4c0c354c008c12841b448666c,0x3c125209410490e049c82464122257cc8c12128]) (by decide+kernel)
def stopd6_14:=stops 40 [0x5b53f4bb70634d53d41e14ba307dd354b04c8fa9f0754ed23c00c1733f06f40bb60f1e149f0030304fc3a176a9828561f18112d3a006fd850176a1f001b6e1d5121a37e9c50b1d11b10f0d13f2c9800ce07d1d42910c3c21cae880bb63e8524828be2109c2ecf8647d5514485da1f36d2414be5122a68fbe982f801022ea938f,0x2a08840f42d7d74886d530f8836f48b00856a8f87c6fe42]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 128 204 [0x8e257c58096101292b5cb96e0a98611acc02564127277e67e330d61b06a8b02487df02564387824643d3fdd7b9500909af3dc12d2090104b0e41c0f047c825843c11e20700c11d2095967811c25011b2811a3bdc5a5c36025453fdc12a220e1f8ad5f4f012a21f02544b70e9e145e]) (by decide+kernel)
def stopd6_15:=stops 40 [0x438d976e34d1ef2ccaa356112c5d17370d0c170225a001b6e1d5121a37e9c50b1d11b10f0d13f34e9611174a80e010f93a206ad51f07c226232ee67d96057d435230ecea2bed7550c5dd8ea0040799f21a2f611cd469c724404dd8f4c1662687de8287e551790b565d0fb08567508950618bb843e5d50d15f54b00112046538f,0x3081aa4725d7c26e21d298f8cae872c974f863001840d6a701c22]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 73 302 [0x2883f29d45664af54d1cd519c730ccd6adc4183c0fbb187d3cceec60b07e05819c73193f3f00f5e8cc50f]) (by decide+kernel)
def stopd6_16:=stops 40 [0x1a05e503e1b66e6d1d08771f8d0c170225a3df8d001b6e0f5121a17e9c5021609f9671c1c3dc3468830d70254d287843b1f3a182c08963eda8006db0fc8536a0b29c187d0c4a6da3c245c31d54d41f54b08105907e1ea9647c21d400305475407ac83e1b549454743e1eae14e8054541f4061c3a46850bcfd5]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 64 303 [0x8e60994265bf184f6bd1df8ebf1aa22dc75f52df0c60582c0e1f1ae4616fe265f0bf8a1ded1387e5a653]) (by decide+kernel)
def stopd6_17:=stops 40 [0x7dfe08f61fa10ec755650fb863ae83f587aaba1f0fddca7402aaa07c37da3ca073b46a021d48f301cec9a8068d23ca084acd30fba89e1bea7ca073a9d4043a87c5145a1f9baae55b305331f2794e875a154cafae28b6f414ea5f1cd19e618f40590f8a8a24188abe61e590fbe79857c5704fca043f89faa8a802a7a1f302f2cf,0x60e4f8c4bf0a5d]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 141 265 [0x57e1f4a601f81e99fa07e07a601f889701392530e14d2b41cc7e81f809c15602706a530f4a780fc0f4ea8595bba0e68ea5c04dc94c3e0c47d1ca61e8a9cb87e09b10e2594b809a90ecf610530e09b10427f5809a931be0bc50166a89f2dc]) (by decide+kernel)
def stopd6_18:=stops 40 [0x4982a538c228a0d47158507c304aa8792bb03154d801f962e708faafde51b0c56963f2a8e59c3d575c08b5870021a4be7d1ee9f9d13c87d4788692fb07dd1668410fb03dd2ebc7e058610d247d070c54d90020b6e4e1d40ab682f2099ce44a5231d904c1927cf5f947f43370975f8c67ba25f4ed21c133cc2018b3e2f18970dd,0x29b8cc65110ec2192e0949f8862]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 161 314 [0xf28006b620cc81c390f5c617e2906cc70d4861f8197a742850a1e851648cb8a9d5f1465e54e17e285a92e2a86e1ef823f3f458d1f98a7bdf15ecc5ee333dcfd29d792eda7abcd523f4c3c97695ecd65abe5c3d639ea33a23f5e0cf1aa5300e18d8c1ea07e2c]) (by decide+kernel)
def stopd6_19:=stops 40 [0x65d00a74de4c4d8ba20dddc3559d8acaa740062b2ca1987cb10d5c25d56311e20a3582ca09523b61f242a29000c51a7c2b920ad7018a0ce1f214482b4f82e506718ae15ae0e3a0059e1c1048fa0060e2993cc68e4763ce1825550e004123f0309546338e0014e26718a60033c0c5391cc1048fa8612a912c60033a88a2498fb1,0x86ec1890f9]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 230 315 [0xcb8ce32c475e0aa1b7c014d2181542adf014c21815320a891fc160c0cf00a918e02a4502a24dc7f014f29020540c7014b207e8e200520e0f053c8240a39c0a790f405388801463814f35014d2200514e053c96f80298440a21c0a71014d2029843d014338052080a391028c4c80141372303f029641452cc14a2ae0a49297a74,0xb756fe6608cfea02b246602aa55b8adf5815332f5e4cb415a20ac9a80ac1c0a818e2c0ac1a80ab91601562b02aa55c15a2cc0564a40a79100ac1055096fe0157202a8415636f9815220a710ca3e840aa9054c]) (by decide+kernel)
def stopd6_20:=stops 40 [0x58739e3f1f8e8bd4e2478a0ff487c2301a8314f86cb3f6a2f84d862a8da1eb15b58ad6c1ed831562dd80082c4c29c0a3d43e3383cae0ff9c0ed7034dc21d70f08b38e0e3f6d987bf5a179c70f08b715a42ddc9c85d978b4a8f6c87695e28e1479f2784d91f6c872900082c1e69c0f7e933e71800531d388ba184346805ce0fd9,70]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 127 347 [0x108438fcc41b0654021e8ff1522e8ff60369f3e98d5157d4355aa1806219060b13a19e045f7c88fd14ccd99560bee6d5306362d3d8599cda752bcc01f8fd19e8e2c1f516a8aa335816]) (by decide+kernel)
def stopd6_21:=stops 40 [0x7aba8c3abefee3bab9864a7efea1fce0c6b0ba20d353e29fcd1f9c37b43e295c51f8037b47d5c43fae3360340789f038c7c47d9e8014a7f008fa7d00adeafbf887f0087f80f8fbf783b845b43b20df70b0ed290073b8786f9cb30c839cf93d017ba0f306b289e296a3d906fb1b0ed120641ce7c3e2890d1f8bb8cf30c7a0909f,0x4480f14e078a383fa7c173199a]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 114 357 [0x286a81edf8e07c28fcbd0430fe981071c0fc0e1e2a9cf503c3f28720c161f81f9ac0e9d1698700c287a07d40fc4246d48a67e81f81c3c473d40f8fca1e5c161fc703c3d1540f0fd0748cb01e07]) (by decide+kernel)
def stopd6_22:=stops 40 [0x222b4c01bab1b7f94f60084586c3b42b58b719a4ce14fb86e338994fac00538d910876b2d9c8cca6ec15ae0b8cf0329f6c1840769fa2c0066a56ff34b83b5a6ce14fa87d52c005483e8d856943d53c90b9d16183b551e2122c5806b221b4864b04a4fcae4c1527cd2a1e40103d17d4480f13eb681e0ffe9c54e2800203c538f]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 135 363 [0xc1de6f0061f509d4b7f134af8b09e4af8b2695be60f8e1bc800c3cc8100181fa384cc08650266c0184f132dfd92be2cc1914c01f1c00f0060820d1358b1c2ac52f46eb1af2e07806219063b0b82e57665]) (by decide+kernel)
def stopd6_23:=stops 40 [0x4c74911d0a9487e6910a34031d1290c953d109947ba0098324f81ffce076a469b1419ac3ff981da91ad866a5f109123ce31d0d960e1b3d00298e9c45d0019c34532d98219344555b400671d14cf66064b5d20f4fa299ecc1296ba3c69f4035d1023adb4845070cbe8a65b3166a611d0a93e36805c10e7cb2aee1dadb]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 211 314 [0x7d213c0be90528d405248b544814825d8d135805ecd405f0828e405dca26b02f643d017035014625c8c175202f45605ec8fa028a401792b02f640fa80a21005e0ac0bd105e482f0405bc9417420bb9016e25c0bb1b7182ee4a5e00bb929782ec42a3758a8dd62e05d482e65605d482e85605cc8b05c8c4b9ae175e5c0f8e2c6b,0x1ae07c06185848591b07a63030249a05f8e0180296495c3c17f20786060480be1060093017f22060480c01053cd405fc80bd9c02f643d017e20a5901]) (by decide+kernel)
def stopd6_24:=stops 40 [0x5962c4344807191290c969c884ce16f89832593600418a9f81319a4c539b0cd38cb615ac0071c10c1617ea4671c64365c1c37390029c64e31640067848a7299821c9222ad690019e3229ce66064bac907b3c8a73998252eb23c6cf201d644047bb491eb03659e403ac8811d76921160e1abc8a4c152913a9]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 225 315 [0x2904300c6100620a268018d20a390c0c61a80c31061080c59400b81005188606308fa0314448051486063081f501892814421818b20c51062480c1905bc940620e061c830a416e250620ab978141882ae5e5061ce11ba2e46e8b8b818620c29b91e0618dd8f5e8f030a6fc60c2101822b0308418322c0c11c0b1ae8c837286,0xc1e88c08d93d31830219c730320444cc0c79064080c690f451cc2ea030041902029e418c3b003186380c71a80c79052c93c0c71d5014a220524e0400c2944d]) (by decide+kernel)
def stopd6_25:=stops 40 [0x1c54a001419a7c3e7021d2efe2b81a68fc46034d13e31971473f1f07c2b54632c3d5e582ff3878c7b428608770d20d50f1f768700182c831c547e1d8335c08970f1ef687001b6e0e387a890d0b0018c5cfc0e15ac7a714062c7c9d840a8ac13f2cb0f7e161116c3800dc0fc056b07c6707fc70638203b538f]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 196 384 [0xac4f9a9a3bc26626b27a61f4d1c468e6a8aa33594701942ae461e52300f320fbd1852359041e20ea0332419825632fc64a3420f04233046158d60065c87a3341f8a3065880ca958102a81e5a331c64b34bd3065923064c832869e19e58c19224b3419320c914f1e3668edf0fa62df19e30644e107a6a96f87a641e510f050266,0x3257c5e2dfa8b0782d647e6a68ef0f05]) (by decide+kernel)
def stopd6_26:=stops 40 [0x60c87587c4454b9c28b63e522848a4fe00d45ee383fe7060c5341164ca92e718e845931b1a8fdfe61f2a165e31a42ec6ea2ac3cbe590022d2c7cbe51fbffa1db17843b1d1f762e182c0895000db61f512186fa30f8cc5d41661f11152e03831f08947f73f2a78014a7498c6e9c7fd63f303b42b5838ff6a0015f8f9f]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 116 410 [0x14c38fa5bf93e01613a9856f868ffdc030fb1438affbe57fdc3892b870c1eb84fd300c3e2abf4d5fa6af82e38b0334f56fad503c716a91f9907d1c37c1686b63f041f47e235426aa658]) (by decide+kernel)
def stopd6_27:=stops 40 [0x28144059be19a1dabda0887f519628bb07a20b971c1c21dc18f8ce2a10ec3b70795c1c7dd8bbe755fd27ce220b8f570e387bb4670795c5e025c807fce1e522c3e3063cad2e7201587ee30f8cc5c60c3b586d5f54b9c24361f7ab871c3df0e4671757b60c1869b07091547ee18f1443b18f97]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 195 412 [0x4cc338131987b7c1330c13a98fd19e08ffdc430f803f0aece3f0f00f2a164f0341e59b5656916351f8865c3498071fe1168d4a3f20cb96a271f822abfef1230593abfee1c396fe8e078061ea0861c03c830e13315392e5115cda68032c5a1d9d30e80af6821964d0ecf4bb30ecf532c1b8832a79742e3fa8529878e20a01d9e,0x178f104d03ea8816600ea3871f981]) (by decide+kernel)
def stopd6_28:=stops 40 [0x1beaac68c39d57a045a60d8da6a015e2126c6a9e54672cc2a64f38c3c37d97873b2d008052cf83cc044a2f9c8cc5de1cfcc741a6c7c88d4b9c0df63a1fb0df63eb128b0e8fce073b1d0b4873b1f58545834fd520409037d48039d87c3343b5ada089005114beb03212d9069647a4502a2df]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 213 402 [0xe06bc835c43fa9efd30f0fa682c3f5601fd306b4807e1e9efd30f06a487a33304d1803c986a10d51f835849a684d086c7f819a1132da72e0d59269a1e5d9d30e2c7d19980e6a889ac1cc180e2e5c3d38e035443f29e41e9e03f0587d1c4070f09c6e06a4a2f4c83e25c3d30f76833240f06608bc0cb113ea6b2eb8f159e2b3ef,0x1b820d990fc06ec8ac1b221f87bb41ba20dc906e080da906dc836c43f01b52901fd301b4200d9945c8c06c8ab0fc06c08362700d81a61f9ac06b4e41f]) (by decide+kernel)
def stopd6_29:=stops 40 [0x68d638ffc07a6a845ac5b4708924f8ce0f29c7077c39f9c7a0d370f2237022da1ce38784586fb93bb0fd9870f80d0df516258b0ec5e7039dc7a1690e770f58562c1b17c6703bc0383aa6040b0ffcc0d354f0081c1ce111b11c22d61c02070f08b0df56716964f008163cc073a679c61e1168068cfa7]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 240 441 [0xe5d9d30fc58ce4d99ef6fa1642be1fa260e110f4c0fc0ffdfdf8e038240f0fc03f120687e200fc3f1683f17b0038043fa683fa7907e0b107f51981c0fca60df1460fd0d178df7c03f06fcc729d40e24b9a9f25d9d34fc71981c199adf11ef8801be21ca607e07c1e9cb87f4d23ad0f4f037a440de10fe39ef9543a887d03f2ab,0x238842b0fcc14d00729837e4c3381319807b7c3df00fc071087a7ce4c1c220de915861e5c37df01c6283f0714974d44c1c421f99983787031172da72e0e192e9a1]) (by decide+kernel)
def stopd6_30:=stops 40 [0x6a241b99f06c21dacc0bb20559026a6c04088629f12c204d71030f59b2c93c46c91d2f9bfab6f9f73822fa22b07843accb86949a40030565cfa1e10633e2022510cfc3d44d07d654406d9f87ba2f30db51f59350fe8d005910c53e859beb0f24751f11b10d1ea04fd43e0163cb1f43c20cc7c46c438789ff044f8058d105938f,0x170afc0e844a40206c36cf83f710483e0f8191b]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 105 309 [0x1a9207c71540f8fd070447f50d98a7aa53a81c3d153978fc1c821ca7ac071c8abc1c82088ff5801a31fa2b7f11fcb8783526380cb90660ca920c434f451faa7aa53071cc7e0e390e0af4ca613c1653]) (by decide+kernel)
def stopd6_31:=stops 18 [0x88b046c3f042c81f63e756754f843a24b16488dc08b7070df7039dc3c3bee383949a87dc4118f90e010fc304f83e8187a23b4b29354ab8112cf]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 77 457 [0x33303751981edf11ef880030e5323f25e3fa692e691f94c4308fc3d3dfa61f51981ca8c1e01a311bef847e2191f9ac2e51fe298]) (by decide+kernel)
def stop_d_6:=(((((stopd6_0++stopd6_1)++(stopd6_2++stopd6_3))++((stopd6_4++stopd6_5)++(stopd6_6++stopd6_7)))++(((stopd6_8++stopd6_9)++(stopd6_10++stopd6_11))++((stopd6_12++stopd6_13)++(stopd6_14++stopd6_15))))++((((stopd6_16++stopd6_17)++(stopd6_18++stopd6_19))++((stopd6_20++stopd6_21)++(stopd6_22++stopd6_23)))++(((stopd6_24++stopd6_25)++(stopd6_26++stopd6_27))++((stopd6_28++stopd6_29)++(stopd6_30++stopd6_31)))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 stopl6_3)) (LA (LA stopl6_4 stopl6_5) (LA stopl6_6 stopl6_7))) (LA (LA (LA stopl6_8 stopl6_9) (LA stopl6_10 stopl6_11)) (LA (LA stopl6_12 stopl6_13) (LA stopl6_14 stopl6_15)))) (LA (LA (LA (LA stopl6_16 stopl6_17) (LA stopl6_18 stopl6_19)) (LA (LA stopl6_20 stopl6_21) (LA stopl6_22 stopl6_23))) (LA (LA (LA stopl6_24 stopl6_25) (LA stopl6_26 stopl6_27)) (LA (LA stopl6_28 stopl6_29) (LA stopl6_30 stopl6_31)))))
def stop_x_6:=toC256 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:1258=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 167 167 1258 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=1258) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0x23e408551f8033c4cc826f0489a8fa018f901ccfc84d2fce600c42427d5ca543b8063e4012bf2152c4b3e8ee1183112d5b6730034f20dbc2306026da392d2df88e71330a946f94115d67300026ba392d205f5840137d1db902fa4fe00738e8b08255d00c3e4013e3f3d1431cbf]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 252 170 [0x6cdcc233d03af203d6b28721e9704e1b3d653000e39aa186306021860b82e974ef1cd87415428b9b15ebeea422bc00cd6239c7162c7168e2a6a39aa2d1ca663f400c415e1066b3008668e2b05608406d62814157e8e2cbbe9e0a2a6960aee205af5318d9ba6fd987a00615e6c29de1de0e801e3594311d7354f090aa73e796b,0x61f4d505c729824]) (by decide+kernel)
def stopd7_1:=stops 40 [0x27300126af79099d77758933ad1a20aa2d0a209a5f16182565d12b6ea61b3851ab1055b3a8b0d462fce70062247e5316135d2469ce339c00eab50238282095d406263e89e9f8b095f60bdc7045eb88a951dc584d7f1021c1139d45846fc065a08dd4e053bb05af0822f5c410a8fe0040909f1f51d7f]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 273 180 [0x8750de0571c43bd6236b5440883c5350fbd5980c3362a61b16d51bf058de0f4361a394c3d162f41fc58d2f4e3881a36b654c3f8a01c70d985531ccc31096aff0063e81f143d127cd513f7aafca1e86f0215c731de1b0f437846d606fcdd310ecd8267de07ea169880315f0d7510866d5336488d3b2f48cab47102c0030c1416,0x23dc7d307a0060871cc1638b4715328a9d4453d50030de421095e987a]) (by decide+kernel)
def stopd7_2:=stops 40 [0x147cbf8804dbc72403fdb0cf854ab7806ba1f2098f010e6402fa01af9070df43e41207138809fde7c9245f801ca3f39801abb81456ea52b291dc00253e49288a3291dc0067823eb6b4610542f80c41067d5d68420985f00c1ab841aee631267161a897f10fea771616897c4b47be260c8fd7]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 210 191 [0x5c0797165c6e64e0b1603cb8b0988362c3f81f1c00c3685b0869d1b03750da16c01e10d5c0e9c0f5160f4587d0de0f42119a382187a118d61219880337509850fd4c5e88e75003378287a68e17e5bafa1bc14f4712f70a3e983df03b9df83dc00c7d302158fa60a200e989f34710ae39aa27f21d8fa5302fbc716b]) (by decide+kernel)
def stopd7_3:=stops 40 [0x3086ceb939844d70021a7c1097b7d0979484174fe256dd4c3670a36055b3a800ceaefb714dde632b8610e670049ca739c00eaa2023528c89a6ea01d5c802087e7500c7c337720afdf77043821f9d432a004677610995c3054b6721345f0c7ce082a65044e756c706399fc13a6f0033e08fdf]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 288 200 [0x7786bbb80d83ae01ae56a95e61bf66006b13689dbad606b13606a9d7743e1b8e96fac46f1c0f8068957ef301a840d12a5ebf3006219869095f9806a1034c81a46bf5790303e0344983780d03de2bd800cf226614c0338e0334b33da354d7c5e8a5ea8133770330f79afed9e364ea07399cc46a98762b0d6019640ca257a2cb8b,0xe129e9803809346f8bd160360b32606b12df037c88a18dc74301be4406b9c54b01aa437c2366e2a88c0679ef370562366e06e600da206c144c0d427796fe0378806e9404c0dc201b640ce2066140ba3777330368f781b240d3201a07d86f99880348e00cd2]) (by decide+kernel)
def stopd7_4:=stops 40 [0x216ade40d3b6848b6f0e95670159d7442d5f44046b680aceba2166fa21db430c047d657cf80acc10b27f11819b79067e69b78460c1ccfa19869b78460c80cfa02d35f0a11ff5a1443e9ee565a746f45360460c31b6ea8a6093ed65a5467002251f1f4170fe0033577b714bbcc94d7]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 251 226 [0x7ad38587a1d30d7c1aadef40bab8865424818c1c068cfaf107797e8c3328638721870afd7efaf4e9d830afc3fa7cf4e15385ef00fd86fb3ca5f82cbfafa8af53105787e7c70dac6fd33deaf2fcdab1fc33d473216797e2b1f4c0a3987d307a633c29861d440ba8841a3980430830c3040cfd3052680df16f94003a983d0a2678,0x2f07b173cc2af77c57900621f061e525f83417951b15a00c430f30f832a0bcc3c1c185c55]) (by decide+kernel)
def stopd7_5:=stops 40 [0x8a2135ba316adba9c4a7d2418e08f9e4013e44a411fc148247d00c7c833f08c183853cf8fa018f9067e11444a319f56a422f50470e8fb58b35f10b13e00430f08b59c4bd6f0e92675009b6eb050aaf885a4f8010e1e116b9dfdb584bdb79c2a3e800ce9efaf14dbe65664f0c216a6f0159d3442d9b405604693cf]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 335 250 [0x7c298ff9e14d0060861e523af3a5a1ebc832fea53ca4328cebd48741ec0f831619c3e787a33d8c51989607c1862b3d7e7d46787d2be9e0debcbf15e2fe7b15881e60ebc3fc32519de5bfb152b0b80f2cb975f37565e1e5efaf2e86178fd86f83ea6383975af88dc15eb2822f90f830df0018abc278b5e4c10fe6be2e866f85ef,0x2036ef1cc20973618327a60586c3d7f6fa1f45b3d53d614ebfa66b9b5aa579b058ded7510967a059b35e37d5fb360b582ba88320e01d33bf21f4f759e2ea57989a6601d9c179f4c2bc3a9a67aa96f82d6caa246c5d9e4b857e787a2b3]) (by decide+kernel)
def stopd7_6:=stops 40 [0xfcf3009849697c50257f0823d052e4fe186023f3a8063e11830733e8661a6befdd08d7c65a6ba206871a508e0517c031f60d7d637b20cfc2306025fa10b6917ce2c233a800e565b14cbe63278624e6358e1234ed220a152c4169a60465822ecda1860549fb2c15a7d58c2442608fdb]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 263 205 [0x8b7f9f93c8bf2edc2fdb8021a40be0849119fb7e37e89e010835f80709d7a46666d20d6579b1ff82187bcc460216706c235bec3e08c806e360851331d4d60849a883821441093ec010821fa7ff8d9bd35ac15be427728861e85f825ca6cc478ddc2fc1e9933c0ff8671cd50df05f87d31ae07e09e1dcc93478d7c183d30fa57e,0x4488222501e1bd62464fa0a82f1d31021841103df6e021e43c3fa8cdde394c3608590d60719bb9bd3663b0f1fc10e34ea66fc10d2089a4f13e6cdabacff5b7eb3fafc3cb0434821c7ffbb0f042]) (by decide+kernel)
def stopd7_7:=stops 40 [0x96a0d2df00c88c60c44c0c36ba01889af9008cfa019118c1aebc6063ea321223e5d008fc4460af865fd12be413f34bfbfe845fc62fa14297c2306420853e7d0c8697f7fd08bf8c09f47d38b34208bd4bf42151fd4026b634a4050844cfdf]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 343 275 [0xe01cd5f9aed143a0e381ca1f8215f0e16a6e72432bf038b16048a64730e08b46a8670b557e07351b8a2d399fb0650dd689cdb68ec4f50a2361b9f887513d7fe1c7e828ecc0c8359f9a1acfc2a1a6e7f62194768dd605d43617c2fa75d8fa14bf1c46ccfdbfb78e200f3f54d05334765583d2bcd8abf2f7887608c21ffeba94d6,0x66bffa0f90d02d3ddc2c86b3fb70be5079f87a13770ab54a6170db711b39d9a2f96e1e94194f3f297e834aeec2fdbd3b0f09f1c20cbe50b0c11ba981824fa66c0b4c329b516ba88cfca61447f8e3961908cc4622693d4712265f2de388431da4618ce81b872197c328e24251]) (by decide+kernel)
def stopd7_8:=stops 40 [0x3fe845fc61fa20613e97c321a5fdff422fe30285044e9f450267e11e9fc26597c03850d397430c047e7500c7c23060eb47c7d00c7ca025be206390fc284d33e8038d6bea467f822274fbd1232bea15b12b5f444d5f7cf30af855a7d0019af8a849fb452ebfe8419184df]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 281 291 [0xfcb06fc41cce6e4099149f3ff82c13222fff5e0b46cdc77c45787a1ba84c946eb03c6704ac8252412825fc4a3496ee386c461f4495c380262404c0ea84c39c0f4c12a209395aca0979776e025c41081dc3fa622dd02cd80741db9dc9cbef04989412d23b56fac15401ddd9d304b48ee4d08382586998ac63ba78c5473ffe13af,0x4e48df9df809c104dcf7e026c6a026a7bfa8df8dfc7e8ec75f85bb41086f78266413423b46eb6407cd9df99ff7fa380999a8aa07f5867e09f674d9b7e3b0f25817e9e6234fa6dffbd7896734f9bd601cdb7e6b6fc4835d42fcd86735072f9b5]) (by decide+kernel)
def stopd7_9:=stops 40 [0xe0233e89ab7b11767d0c31bd4106eabc8661a67efbd08cfc64057a385ad0fc5ec23751a7049f4709da3f08157c4e57b12b40ab4fa00335f149faeb4bda928fee96f09941a5be018c9ae806326be41be9408c006baf18197a8c6568f974023e197f64850df10334ff]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 274 314 [0x3a4ee7788641a00d3b05a03ea07a7aa26fd77d3c5d83a0fff4c3d165df4f54a68ef4f00f820c4f7730c3677e19f85f33f2fa0617f3f33fa60a181ba62780061ad8333f8e259fd30a04c18380d746ef4d62605fa99f8aa600c7784086220cc350cbf849dd42fd37e13f94331a6c9430d368df8b21da53f987df9ffc4ecdd4fe5,0x3182fc1076e34ad6108d6858d268510cb5f87399be750a1bd6611b3ff87c6cdd02162bf4835820f50385bacfcdc]) (by decide+kernel)
def stopd7_10:=stops 40 [0xa340ab5f4527f30df80917b6878d7f0b380afc1887f1a708cfaf0c3202f50c8697f7fd08bf8c16b47d0cc34dbc22879c633e865eeff517b08dde0bd7f7fd1a75fd6b52fa2a8467514afc1245f70023d03c64feb0d3bc882b05b59f7e2c77911960a09be89a8280113f9]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 183 319 [0x366106ea601710841b81f5440b45b37830ea607f4513bc6181f24f987d30fa1b307a20601ad8c10d60d468900751db7e1b3bf33f2fd42877e67e07ef00fd86fb3ca1fbc37c1b5af007971750da160f437846d60f6a3e1186f8a61fd01cc3f94305e19237580fe306f80fe16]) (by decide+kernel)
def stopd7_11:=stops 40 [0x24e1b58e1220e7635ecf6fce8073d5869de44159f4038f9034e3d01f1c745b59f7e2c73c8071d58e1208ef2232c14157d0cf704d413bcb857d00e3e40239e89ab3d8018e3a22ecfaf1c0c31dd4375858d0c24e790015e08fa7470f4a7d3655bc7149f4018eb8fad7b5f1eb37d000870aaa70f9880ef]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 209 324 [0x8ce4b81f5fb9a06218259f87f297e2a0bf73c91a59fb15e018864beb2e28648c976a401887cc830221a6cc3c6f5066f121942fc5972f3782e4f8e7e634778068856e573e9a10cd280602181061b0d78231f4c14bf06cb219823578a0b588c6d62eb2d70007af1448d63e8acc2366e0bf7bffe672b4ef0de0f4e71da7d2159ad6,0x906f5a58c73157e363bca01]) (by decide+kernel)
def stopd7_12:=stops 40 [0x3655bdff4714bf801cc7ca94c753bad795f7cf801cafca642851fc00e63e53263e9ddff47ad3f8aab1d1c7d538a0138d850b094d834aa0013ec3e54edecc2ef04146df492d3f855b3e800ce3e299fcc5be0922fb1c11e8041b285b147f00e3617ae76e1c0cb58ef217acfc2cc12df1c71eff]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 284 341 [0x15e637539f79c1eb10d831708cde4a595f975a1ffc7e6f1cc365baf014118319e5672f38557d621edafea20d56943d2aa39de148fcd97bc03f7aa81c281bde77942d4073bc378bde21d7d07cc8c6418688c85695f987bbca27f44642b55cdfbc4fe98c866e2978f16bd0731507377d7e41a875309730de00cde365c7b37bcd87,0x50282afc1436272f42ada1d3ff4734210d35410d62adb5127cc18ef02a5755e15f823bebf16a91f88641ae6180b82824f816a0716473328fd57bffa801a8621]) (by decide+kernel)
def stopd7_13:=stops 40 [0x2237d68cf693030d819ec3676faf9f00c68cfc833d28119f5f3a019ec46faf1819bab457a32933e800931c7c3e190d2feffa117f185f4031f08c1830ac0460c0a16fa1829fc031f0cc34dbc23060b3b3e8063e1144aa319f4031f2054a38fbf]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 262 359 [0x75200ba112b8c1732da305b8e005d0c7399af5449196d45841cfde0b993eda9d82c1750d85f128699f82a80b9904a1a67e08deb4f9b59feb59f9b6ff1adbf31ac0382e4417120b8105bcc7f5e2c19f817220b71afdee3017135ff6305c0ff8c16f20b71205a11f99e02da416c25782da416c2233c16b35e9d730457eb02d44b8,0xde465bccde361bc02fc4f4602fa417c260d9cd0908cb5155ad01f00bd9106f9eef373465b50de0dab99f9ad08017720bb1974232d40bd105e482354dac16f20b6110239ad1c05d4802f04359ac17731c46cc02ec41]) (by decide+kernel)
def stopd7_14:=stops 40 [0xc2deffa1469fc03c63e1569f5f3e00330527f315f488b872f641e03643f8668c0eb47e01131fd08fd93292803663e1368fc02c63e17a8fec280046b1f1b14fc2cd2f8024c7dd26fa4c6cc58c24418fc01463e591fbe7c031a1a53f7ce801c10fbd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 350 383 [0xe6c736717d6278712039813e60d9846467e0f45cf8cf0dfaf1f455e1e86c17305a61b57312ba54d03a4a9a9e8b140342be3981c03a89f0a093e1e88cf00ebd1b6dd7858473aff05000ea579ec1fcc1681f14da6e13e6f582a89e1d12681b3deb00e9d21118f08ef9733cb53bd5449e388f0c946083639a36087aa16386f2bf3,0xa1e887609f0a779ac3c70e465e880339860a08d980a830fbce732720c461a05d198cc818983039d8cafd1c58a77998c40c3806242e20dc0f8b1c0f8a62646054bda177e4e612761abf147d1080f8408a475f870c7ff]) (by decide+kernel)
def stopd7_15:=stops 40 [0x3366e518412cea1ba90018b0fd65fe49451f400c247eb249e9e42e58e8636d24f5f4aa56f0ab049f402bb0668b669f401dd043d2b667c7d0e367460abb23303bd8106cf4c7df36a98fbe6d4324302058598a4e018fba54c50019d840a3f88c0f75006038f9f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 420 404 [0xdb5d7e01a10d51c5a18419866a331d8d0c6923d66506350e3f00ede348ab40a01e037ae39de228d150685108337047e60a2317a2d75fa0bac8fcdbe8fbc282a89e1c2c730ffe3f02e28260c2718ce5a33519d8f5e3d9ace31f40f5fe401a7b6f451cef3dafa20e08e7acafc19728dbfa073f458cf2a7c065886ca73d6231ee1c,0x2000c35ac541a235ad9a1d0fd45aa2c2b8e2101b58101bba61f4566b307a60f441aea2d7534c75fa14736068d87a272f40e5863e98a3ff8fe389e38b04861b12739a0f5f87a1b0388cf2c7e3869cc539eb318f72870499c5c465bac4f0e9c4e0b030cc6339c8d0468e3d66c3f9aee32f4afc3a10dc22ad00f6d75f801c710fa2,0xfd153160c688c46046c00c30551cd11a36cc3544cdd307a]) (by decide+kernel)
def stopd7_16:=stops 40 [0xa013ad850a8004faafaa6286f62b2115d44d4d6d538a013ac850a8004faaeaa628679002061f8e97da7d0bf6ea366c1716f212ebf46114b3a806ba2045d80b161856d9ce0018daaf1f539147d9ce3faa01dd79341840c3f655b547d68dea1bc3728c1476ba6d29f43fdbaea1808ffd]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 309 432 [0x101e1a192a30bacc235c0996eb060f4313a102731da006b50627990d0c1e985ac4aa60b0c305083b0f54c02185394607e0a131d2e8e2c53044934d7036b473028e428c366a8b0b04bacaf4d3d4304e1063df1a70c16ac9e8baefe3f1191cd205a4fb5138e6be2881388770ab1843c8f0fa610a6bb8065fc571c58b1cc1e9aa6b,0x11ce6f5c98c03b7cfcbe46b7052f94cd4aeecd7263ef03e8e737ac9b687c51cd53d47830c2030b0c95185d6611860785864a8c00f58206181d4235a08e7ac1438e6865f2814cd046c]) (by decide+kernel)
def stopd7_17:=stops 40 [0xf8a99e45b557562c03e36c925bb6790ab1594baaa714027590a150009f55d54c50cf200438e85fb751b360b8b7909708c5b94fa162c30db451dae87f846eab6e8d4cfab1a0049d642e58e82336806ba204659b4504b74036c867d477932157d13504db201c35d0f947d00e1d743e4df400208a93db]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 266 381 [0xc3617ea02fe43683f5d40f807c5e9466f5f58039c41cd281cc20e59215a0e5129da0e418e6a980d8858106072898071c887703f947318407d538cd82b8e62f4d5306c11b8e035c568e23600d7930a3983d1580390407248ba309c73039040f01c73af1cc0e3117c613c20668dea8c230583d305b984c63057b70651e3597bcb7,0x13d607cc0e891646130c0b63a999a1472bf541fea61f4c00e71018122c0e490718eb399b2dc073483a04180281cf26edf07eb0730c48d1ccd9df803964073cdc8]) (by decide+kernel)
def stopd7_18:=stops 40 [0x5009ad8d295f30d3f41465f00a7c265130005fdaf89f8248350fe35eab6a9c50db200285d75533c8010e1a12edb44e5bca2bb3e8075910b0d1fb4adea3c807591049ad212269a74035d1020a96d54e2875b2c09d7428540027d97d533d801008fc3db04bb378028eba58d33e848a8faa71400f8093d9]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 335 465 [0x13ea6794043af2fcec6e1e0f41fc36000c91681e1e98a163984f0dc3600cc15f519862e661407f0370c8cf0a84078fa6043451046351358a2787a15620f5d88e433186800c3ecc621d06640ca9e1f5e81942de60750ca5c350b0e1f623c9c0b50a140310c7d316a2783fe2ea81e9e5e3f89ea2420e2059aedc1e85d65b9809eb,0xaa0786d9e6880fdf2c10835c729a03e46e0af5a595b5f8713e39ae9a04f49f90061e9f2fb45e1c48d9b86b043357c866b411d0613a9883112ad0b5e1320ebd17f9021fc261bd4c4ba2627110751030ace6780682657820fe676370e5c]) (by decide+kernel)
def stopd7_19:=stops 40 [0xe3a0f68240038f57da5c14feb7ea00ed955a3d801048fc6c254bd897b3c8078ea6726ce601b4c308047ec6e823d5cef38d85cb8e9d2f738326097640126b7797b0b947479359c9a0479771474db24b1b4c05e51f9cc0009a7c1b8ef75e19acc36f0a36fba99799fba2008fef]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 310 389 [0xa80f9107fc0f9907c880f895707c0b307bcbb5f86603f83dc5dc26600f690af0d71c5841c6d048457803d87581b67aa20d60b2afa80f69a80f610c03da4af0586781ec257b3571cc5787a17e1beb87a20c578aa648457864356b4731f4a665f42882bc321a6b584601eb2ee2a8aea2c5e880f8ac5deaa073007c1be2b8e60298,0x1437a38829de60f4b705703a0d6aa61f442d63e885af03ea5081f63501e2352bf03ec4671c07d0803c241ff07a1be3f4371cd1c362bc3307d498421f407cc95f81f5233300fa1]) (by decide+kernel)
def stopd7_20:=stops 40 [0x36520e514857f4c5f6730035fe4c1011edbc8f4bfa60411e7cfb390008eabe4223f9cb96f14095fb408f47f01a147cc0269e496c917c57862f38962e3b750c1feccfa9813693e004387845b6714d811f2f697152fa2ca803b672a8f600438d897b7909758c5c347b70b0058eb217a19608ff9]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 282 341 [0xc20afc3e392e03f86bfa8aa20d60fe18e07c5e8ad63603ad75abc0f8108c649f535a55107a235c259b8341bac1683584b9afd4565e983d307a6a8906102f1ba8b025510b07a57a5510b0fa2a781fb35403f455407e483f050ad61de8e4beb8e2399ba86ea1b007908cc1f731cc1bc7303ee4078ce0f4d7c370d88d50d8fa602e,0x80883e04380ff1370bf331d87b37601f82012040041ef3aa03fe407f8879877330c0fe9af4e18dc303fa47f0c07c0f710d2e6154]) (by decide+kernel)
def stopd7_21:=stops 40 [0x2e5a0568afaa7140275b0a150009f4df0ca95ecab58f9f38c0b757e0847d9ebc041b2c6c386cfe731f3e00533f11f5f57250e25f313149e00438785fb6717104badb0609766f00d6f93042466b9cc00b811f2dce47df00bff241011eb7b447a11eff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 449 511 [0x3c8600838841a420722e0caf771cf8ea04184082c806c184144208291352b6e1f4c1e9463a8b0414477a9820920ff8208381fde474a34b1b8081c9da32ada1e9a39820721e9814b89982b857e1e3e9de30f448da6f0cc7d15c3c3ca10310814f8657f98d144ec0b9dc20425ecd078e3b0dea17e080c8efc183f81701f70607c5,0x7f0821420735f486070854a02d499b50bf042e6a50620dc41781f042c4215227d026a4ed0dc2fd618a5f02370570e1d036a50d0dc2143aa697660ae1e2e740426421222e2460fea32b5a0b411a9035296ecce10892fa983ab7d62a9a07415a9536398d2ecc15c3c7d3ac75102c485a6f089d341d5f0210201e3b46e256b59808,0x4f63d7363eb197bc2272608488641069661f363eb1844a4bde0700830bcedef9b1992d08988ed5beb01cc1059e7670894bcedef9d19c0d08908ed5beb04224efe70f9f1f58cbec22326a9a5d982b878111108848440421f301843c4c10b90858810e908708797169006abe8fb5256ab87bb86e04364bc21a284010c90860a7cb,0x5442a8cf041e43a4656370426441071e7]) (by decide+kernel)
def stopd7_22:=stops 40 [0xe025d55fda5d34be562c7cabd400a9d860a996c0089b1fb8778216f5f50843f8069e49ac7d7a004c7808965907a5bc0186bef7e8012344b29fc035d0b16180a3602c586058c11f36805d157d4a47f00496afc1d87f0032ac7d73d0e653ece6000ab047d75a5cd04df]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 380 403 [0xc3b12c0af5845455ddd046043d3f841f82c5822f26022e2045a6a0799a3215a116108ac87773756b07845455c5c1fc08a4ba5e09334f611410fd1bac8101fbbeba0ffbc3ddca80f3660a7ae60c3bef0a60b0812d8766b81b590344411ee1ac0688d4a621dd4a7510ecf70d69e8b473544203cd983d307a20a1ba981de8e4beb,0x8154af160f4d7823b211814130a6b3f4a62a9aa61da0566b591b3739f0efbf5d01f02352011d9407d428738ed07e2c351a6b5aa638c209a0ac0f30474725611c9a811c1c1fb246106d08c88462408dc846c439bab03c2353ce6d7797846870b0b0ff0708ccf7a56119108408aa2ba987660ff5c231283c3f46eafbc3d545683f,0x9e31df83d0de4f45]) (by decide+kernel)
def stopd7_23:=stops 40 [0x41b2008328aea0135b0a125345f41d69e836c4196ae73ab6c0044823e5d2c37c69412a3e5be89195f7db76fa804d6c69427d17c002e07d6da25b5fc21c12fa80e3f8ed8bdf470f08371f54e2871b2c09c7c04142b001013e7c1f39b62ec85fb7539b049f4023e6be5fc004bb0fc454d6d75d7d45b04df]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 425 407 [0x2107a8d781c906847e420c200eb901cc20df94206705a17575cc0f5e0f3123f24da047842433963c4fe47e1059090883ac41cb20df104219c16b2bd78fa62f4c1e980904820460900847c56c10514246411f9c0ea9cf970af08f888209219cd320820847a41f720f290750a0728837a4104785542e1a57e02d4371cc7e9de1be,0x40eba89dc620cd0af362afc24f3de21d8210049c758245786c7918736bc083f0af0dd0b0fa2366fdf85e06d68e049a52024c2125942d2e125108a8848e6bd9c9849279e8fcb7c09008af95e124103dda1239083883d041da20e71070495e33a9866106939848a41e720ec9073483804246212112bc926847a50e6848a41d8212,0x1fa339ce368c44b5e9a730948eb1df7823687feb5849c7bc1086f18216b0421c46085ac120731d7e611811b5980948c70d82106b0421d466b27f8e20af2f43604844c96a99f844a720cdd60ed919c1cf20e29070c97d20cd0944bb107a2009]) (by decide+kernel)
def stopd7_24:=stops 40 [0x438261cfa203a5f5dd622f826b708a908697df9f71af980b0bfd6d8216f6bb08288424020fd17c38d9d19198106a9430955b0897117413ac862aa607bc128a0c0076d4500951f2d801db45f90a50102c005db65be8d7d41665b11b5be0072411f2daa40811be142a956d02412df0083acf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 372 579 [0x32826150d35d4671c3781540948ad608dacc84155ae38cced1ad608c21d97c3bf2dc8cbe211b58102e150d0c1291d63bef042a885ac10aa152d8e630ef5a4339ce55341f968ef5a5adbc6d7c7e1f8534461b7e1a20aa68710efbd5a8ca1f1f9de084154d35a0409616b0940f79541ac3670b442af41279ef445a5c1f1f95e0b0,0xb728da08c87fe085acfd11ccd86ea68e2d661f4d9ffd7e60958804a8501f50a468738ed47e2c625a6b59046ae5412990f30a3f058b15e5234375307a60a56a1df785295a80f371c299a20af0d67397dc43b58586b324f8e3f6d10b5c70a66d43634ed1f4453b4095495e05436a1b284a8425]) (by decide+kernel)
def stopd7_25:=stops 40 [0x179cd237848a9f0019ef8f96c527f3050d5f5e51fd70fb1432010f8f4c29e146813237c6d4a043e5d004f9d09043f1064ea3c013e8c2411faf1880081493e3f09a1fc02d70c2159c02d71492010fbac25884917d784823f3064a89e20c8d47805df43e608ad19c95d860ad6c5cc131e0225b642395f303620fadb0010e08fdd]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 205 424 [0x47354d5317a609860e60f4d6b60f4263b0271ca62319f96f5106a88cf1f4d505ac012b9102e39a3983d025721e9825725e98bd307a62f4c01e5b8fa61f4c229938e23035a411b55302300d6143baad61269a647e12610255284643ff8fc024b2a3f2bc7fe18c9ff8216b0f4453bc168e20a779a3850da16]) (by decide+kernel)
def stopd7_26:=stops 40 [0x21046159aba1628614f0a357746c4be011f448c865d17c03113196c6ba16a113eaf7a1f2391091e0073c91f15d416600707c7c284634b6746592faf6a9ebd640213d15ce3e63ebca4fc00a63e7097c30870f5cf9adaf486f801048fc6c2551ec0369861049f27319d195f305193c004cb1fe09ec394b6c0087c6938f]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 264 600 [0x310e9b30adf14f14f1cf4c3d1ddb853d8776eb0643b04dfaefcd4c13f54414c38fa604f3095b860413a96f1ca668e1b0c1e987d3471641812077ad5441ac43b4835afa2305048394970f44c10b07a62f4d660f410c7d0c30c08318438e0062a98a80430c007516287a145920d601ea09893b0b7121544f8e20d6aa2d608cf8e6,0x105e63]) (by decide+kernel)
def stopd7_27:=stops 40 [0x35204da5f6c21a785eabee15dbcaf85ca3a33f66e4ba39a90b632e97c423f491b22c4248a5e90b29c1141be16a32e879f307d884670b54bfb215d2b85aa32a21555f8534851d893c2d439502f3b1032e88ce509195010a57ea31a6c60cba3cd816a10fdd]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 309 605 [0xa18285477814c041976368fcafc338e1435446f5798d7b5443b16b1dd3e6af1ffc3c380069e21dbab0df47b96278061cafc176160febf16f84fa88741a1a3984f4f860a78e7a61e8eedcca1a694cc6bc232c813e221a6db85300fc284ebcbf0f449e6c43b0fce70b0db6bc743fec50db71967e9e60f4378b7c16e1bd4cbd0de,0xca66042194f471588831df07a22df5430edf20752df0cf1a9a876e666c1dbc72276d3fff1c43e89e41b8721e55e83e8e143d35e37d3884faf4ef1fa1b]) (by decide+kernel)
def stopd7_28:=stops 40 [0xb55485fe941a3c005ab0e9c420f9859f4028daea348df01a147cc5069e8d2c917f53026d87db0870f70d76f31f7473c050dc7c1d2a2e801140d27069d2a0005a843e5d30b7851afba135204da3f6c219785ea7ee17dbc9fba5bf717d6820e10f8f42fd5712f412b40ab42b55743fcd7d818edd]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 269 610 [0xc8a3b4d0c2040b0e1aa68e21d82a62c21dd4d1cc630ec420d65e8a98877df510538e0060816187d0430f4c3e84188cfa980c30f4d51038e2c1e8a182a62c0c1d4c14f08cf0c53d512b70d868e21da7cd510ec381f0c3ba9dfac143d3050f4d51585347354292e80f850f4d1c295e625c0a2b81f305be077c5be2df16f8b7c3be,0xc1b1af0fa140030f4]) (by decide+kernel)
def stopd7_29:=stops 40 [0x67a6361752888f8ba014e84ca26ba39a9f6231835d78c0cbd4b226bbc13e805072a25ba305e510c641850214f9f57ed278846b635049b1f5f95757dc9f0067954904debea8be687c9a4428f00be297c9a431d36c309d2a14c52f843d06bb0be97ee2cfa02ded761746f8008965d512281f2df420b58cdf]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 291 608 [0x6d38785b1cd660467e184376d09b0d497a604d654b6813612f44532f9812009acc721c688dd30871a23683d114c43dedd63e89e438d0a753582cffbfa82ea210816197d3473060f4171ca71cc7e8b47123471630fa2157b7e04d4639a380187a60f4c3e88760a98b08775354581545ac51cc61df7e1d2684d2451f860671c286,0x2048984e04be5b3084f026f21371f7047e8dfec60f451c4fc27e5fcb209ab7d71c54e394cd529885536bb735d4582]) (by decide+kernel)
def stopd7_30:=stops 40 [0x9eafb915d7f93ce13e85d9245f00318f89e97f78dfc86785c86ea358018d3c4f56fc867ba0dd4d60093d5f8650fe615b4310447eea2ba8fb11d74332775d4c7a19b103ee51840282512080f92fb799eba18bb48127a7d1f52286ba61935e34003143f5518727d0cd1dd43ad975e3819136a8cd050fdd]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 261 625 [0x50ccf0cf00061e844b454f0200342b0c1454c2750c66d4c27d6a88bd1c352eac80c5601e028bbf2f99f8b2bcd2bf57d08df46e39815833c06f534729d4c09e234709d44a5b7588dd83a694c6e7f532799f8604f0433a099857a6a6b6a1308c9a67e0018a9abcd0a0913297cc1e8418532f450c4019ee186134f0a82753bfa98,0x352e80f8539d9ba1f28ea2e36cc3d1997a006021acfcc0061e844b639800cbd3]) (by decide+kernel)
def stopd7_31:=stops 40 [0x32231835b78c0cc9b98a6af628ead87fae618e9e43786ce28e97c0526b7a93d806cd6c26d3d886d6fe30cd9739e2094e6f3eebf0067cf070a23ef68461fcf0f8d43ef647e1fc31d4b675fd57c3fd770c74fa18864f1f3385da5f00b6cf070ac3e7b13d4ff21be17a793d8025157e19c3f8018e0fdd]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 307 632 [0xf4c5e8018b1de7bac53dcaf15e10078430832bf1704183fe2ea8af272bfdc2feac7d105fd5833c6a8939a388d8163072bc12e79bd13f511b55e0848e78effff81da02fd1df95f86076603807e3e8877daee8563fea8efaa60f4c1e95e4c7d15e8e236086187d0d8fa106183600661e0f4c0cd61170fa194d301d68e143d0a18,0x2a578862a86c1484dafa89e60bff7817df54775822fe9d443ced55f51087f77a650afa88982901b81df0cf03be0971e66bb8ac7f]) (by decide+kernel)
def stopd7_32:=stops 40 [0x30a9b7323f4f618ea5b1afea002ffb5b5354f600865ad9b0a7b10dac310cb31fa62a62850090d6d427b00218f85faee2e2797b1811fc8a5770b14309be73003c62731fae01bbf250610ccef181aa37322d4f6f1819a3730eb4f601adbc60644dcf411ef4fb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 372 644 [0x6c1498d0905a4f0ef5f3a86270c0cc83e102c003afd5302062c58e20627ea985aa22ddc30dcd877de0acd1caf33fa1bfee9e41984e141a115f8e711869f5e1ae3fd45efaf8b5121dc0a051ff187d098ac582be38b585fea88bf481580ff8160bf46bc27801e10c12f746bc06c2985d1cc5fab9377a650bf1066ffbf058268d78,0x21fb682af2fdde996a22929b4809b5e0814a6dd510fcb5dc57877c3e8018b1dfbdf14f72bc5793f0069738867784195f8bbdf04183fe2d4f7a8ac1ff272bfdc2feac83143d61a5ee8d7a384e38e57955445d66010ea2064a3c3bd752bec3a8]) (by decide+kernel)
def stopd7_33:=stops 40 [0x29cb5b1c14f600431b0bf5cc6053d8088d6c8a5398060d6c2c50c26b9cc7e98078ce7398fd300dcf9283086637cd80677118c1bdbc6060e16e70d681dd5070b00b3dbc6063ab6e70d29ec035b78c0cdcc3847c5884683ba5ec03223181db3c2a6f0ff3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 350 661 [0x1ef3dc0a7cc7108de029e214e91ee6c7109e053250aebf472bcdebefaffff86d1c8c29c3aa1bc5e88bf10ac7fc5e98bf11af09e6c29b205347bf8e63dc46bd1c4dfa374c3014d9f78e62fd5c29923fbbd3efffe2efc29a31cc5fb7ebbfefcd85324fff856235e1f40a6085553995e6f5d78fa1b4fc014b90a06e98abd1ba618,0xaacc702a4227ea893c3d35e29ea9ee055451acc14f05545054045fbcacd5a4f309e14f90de13c3d0de8e7be4f0a948552429e2055042a735ea1e8e27a1fb6d40a74e0a6ceaf0a64854c47f29ea9ef82a521e8ee1521c20a8c8053e40a78ab854442a1263673d6a046c8ed4813ebc5737ccc6c29d3ac3be046e3bd3ebf562be15,0xf40abc8418579bd612636a054c5175855c4921a152902ad21561af50c2ab386780]) (by decide+kernel)
def stopd7_34:=stops 40 [0x3241f3bb2175487317c31b4acf0e22f87f9af9031d2e85da5fc9e291f13c00c63e27a5feac8afc3787f09b49f00d840c4e0f09b47ed8409e9f1784d95f119167b60bb40057c41b5adf0da0fe01b3638609b56700d7440c0f33e36b6c813a7c9e30c2d1bc00863617eb9858a180dd46b0e36746466041b07758a6ec1c10078fdb,12]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 297 687 [0x440c1d461aa086061d47718a1980030f4d50435a38018758043198ac5b273dca3b5800c305583ad1c00c3d1c4618297a388c30006182d4c0060b05327ebc7347153263e884f0f4d791323450e3941a2119757e1f446c286a897b8546b3544619b80c2d1f7f8f711af473830c4c2d12116bd046210c7acc279cc30ea407c1a2eb,0x1fd19a66ebe2f8e17ca7aa3ba16dc27e19e077d1c00ea77e4e19311803c57e257c4ea316b0030e25bde0abdc0d8b1efa3801d]) (by decide+kernel)
def stopd7_35:=stops 40 [0xc950adcf97de2063dcca61ed1fde303666ead857cc3330c39f1f7234a87c1f0c303acfbba998fe3e62fa18634809cea36e2be1912eb8018c7f225f0c3341f771e11fc6060a7d00afbc40c2eabbc3c88771fc5d454d17c00c6642baf181b03751372faa0635b1b72be6153c3325d700318fe414d57e1d47f182eefd]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 321 700 [0xd8cd846bec77f528c65f30ecd78e17c4f00f017c168efc4dfd28e9858e2317fef4a34fc093e907f5880bf477f50bf58289e05f4f03c0030d628e210a39ce9fa63b6fea530a3b85300e5464d6a851f4d62286b887751328d2f97a27ad1c731d443b153132ad2fa7e0af262ccb34260ea3d66a81f829edbaa4aad261e84c27b694,0xa5c6e0d52bf2efd530fa135aeb0132f87a1b0cfd633f305fd08c5601e048117e914632f88760502f88539b87d1278713d3d8eb46019ee2198780f5800d09e3e8f5d4420ebbf2af7105fd08f4]) (by decide+kernel)
def stopd7_36:=stops 40 [0x1921fd017688de56e8603487dc8846d0bb40dba1b6a2368a9a08fd1522837f2114a571b727c015babec061fd532435f1022ea3c0212a1fc816280018d3c4f4ef319127995a0faa2b801859e272a995a2bf40030fd1c7d50f4e2a7143921b5c01675554cee59bd4008187e0e5f620c2e230fe7]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 335 434 [0x868e7be118697a055240b3c9aa60b20a0a28859c42c2216b93dc2d6216a9c1639675babc1b9216a15ee05a67058c50169102d021449c16890b34837042c5282d035e4d1803c162102cf223016710b34884fc166102cb25671a3f942ca29581649cb24fc22cd111e16410b1c858c42c5215290a2085884baa3b970fa050e6a156,0xbc04d005b67bd3ea232b740972681d27a782d4d16b4f1f45aca61f816e109807e9e082db3ac76212c93e91b0b935756e00f1610aea8d783d108c3bd653c3e8813f18c3b3dc3582e4d4f827816d106f085b0507e0b648787a8ec0b688785b241bb31cc6416c10f0f8a790ec3d02aa204da553c08769f30639fdc776e27e4f4427,0x3ba8841d77fb2e4d13c46]) (by decide+kernel)
def stopd7_37:=stops 40 [0x132e3a236596003381f5d2851fc6044afa37e3f86d93ef40030fc3c7d5017667a71538a1c9073e0040c2c9c762247f188e29f42fd571b34171c8860746051b743039646054be211f42948c8482884e6f85d8dba1f24144274887488557de7ca27220db42ed110659220508de36edf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 400 733 [0x4cd0583033c2108cefaa27ea88a8dabdc9f5ade893ea20fd5b8803f056e01b06ae308340c3e60c0a18473fbf7841bbcce3850c1505e70efa71b53dc46bc147d30ef59df4c57d3d041f382a6da215d51af07a211877aea53d513d610cc8a4c3a79076e9e01d457d1dfce2787c512bfce9fde577aa07e226b69aa07f4ca6731007,0x13d60df3c1e19b83cfc531a784234815471cac5a2362b71a158b41754099b7587a2c8c47b0d62daee234552d46b86ba85010ea468c2d4d5301444b8d42040b15f20d83dce57a0f9070f551acb1c8608a2665d6bb4a563511eaf4b9a8a2665d914287a58c432fc78a41a54d41c8c6258ca57e407c95b44a5a6884258c4e17142a,0x143d]) (by decide+kernel)
def stopd7_38:=stops 40 [0xa9428321afa15880080cf3e3f1263f863af228e6f867863afb1221fc0447b2f867e667d6864210f8fe2348cae22d0a7637c00c1733e5de81768241453f4be10ed76e0c69ea7a83c257c7dceb80181827cba176a9050a97cc256b8c0895ba006fd0a02ed17c006db2ea890ab61c6ce83183ea88cc08367a6281858fdd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 375 451 [0x837ba46bc017794d5b4180682ea80bad2198051e6a2d605dc638169900a3886b00bb4a79dfb02c0b4885f850bbb40bb087a61deb0baca03c02d12249e6b02ea217e1c07ac05a0443ba88032f9af53408584d1b502cf2213f017b111905bd40bec86a817d1417c98e6b30174902ce25e88a617c12f85ee4c017418e059a6a22eb,0x81c620af8b41c3c166320bf48787c18483e102d9e077c3be0f4d1cc0ed007e19f85b980fd40fc54da68e20ff5bb06d02f521802f4218425cd0bccc7e2c08d510ecaf0d7502fb26a817190f40ac88610ec3d02b1205f4553d502f920b005e442d63840bd8efea05f04be21d826605ee6a5b81789c3b03c02d531c2f81781483cd,0x2fd21e]) (by decide+kernel)
def stopd7_39:=stops 40 [0x81475d2c89aff04fe0048c21f5789b1fccb5127b54418610297c0239a1f0c3cc9fd9239a0534830c8bd00183d5f8990fea9845ad7f337d14d64865f6441c14a8d06196087cbac1a4f8060b57e25c3faa500902327c5410be00408c9f07a16a3f12a9f8027c86da27e85a0c12d12fbed9d69be015b106deeb]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 199 766 [0xa6b77f6fad730d87a2c0a987a5300f43b86b0f4c1a987b8ec0e53761f5307e1e94fb41987a6b123dc3589f036170b3f367e14c2cfcc67e6cfedd5d988d96f9fd45aa600eb00869db543a9de628861e1ea778ecc41d42879539685020cc2028787d503f08a1e1f540f0c2cefd503f0b3bf07a77e00c0b1c]) (by decide+kernel)
def stopd7_40:=stops 40 [0x24ad75e092998b18453ea86ba60a34d1872fa1d6cd0cf41142b951432f447c5d00a74265135d1cd4fb118c1889ae888b07e4b375e011010e590fa01a12344d003aad46f52889b543ecb33a805072a26ba2f29f43ee133a842b7d50b7ca666fa30e9fc3ad9a19e937ca6044113dd]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 247 297 [0x7c9818490e6bbf0f867e13105f41f353b7a7529a42b7d515315b82108ddb81b10b0614506c12269a68e229a39e7f8be5b87a67f6f50de0473366b2f459fe04f26adc54c49e1bc67e9e830922b376f50dea673a96e0b130cd68adca623986104b70f441839cfd5b8183933f31badc6ca1f59f982fa75d85f0ff7f6e5f0ffb82b7,0xa980d983780d9810914d87d6b39c030a34cb6faa1b0be19f84c417d0]) (by decide+kernel)
def stopd7_41:=stops 40 [0x6a68c7e136c3ed84347806ba203cc21f36806194be6169bef29f00e9a7a3ba7d26b44d74ebd185d3e9820db5d0aeb3eb288ebba8833d2014fb799eba20db58549f4b2275d7c2c222eebc02244021cb1f3ebee8c497d4756758039cf45ad813edf5d85ec23ba8d3c0488606fa2babfb09a7d001fa10f9d]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 176 779 [0x366e1e9aa00753000618282d5302c96b983d30fa2f7c16e0856add67f6f5167f6e0aa186856181bf3bf3bf20d6cfc54c0d95f8619987d30530c18efedf5458a7ac969bc2b94c37a3983d30006afcc43cffbf2cc6be0d5aa2c5d8b4cb8efcc18106]) (by decide+kernel)
def stopd7_42:=stops 40 [0x1608b3a0040d59f0fa38a7d88a997c01869ee857d830edf4ed58352dd47af337d15f4fe76aaee35399dd586ea32ee63b363fe8f9a7f68762cba03431f7fd0c14fe03035d7426edf51ed8576dd40606be26e113f8032f57e2743fa86b66193278014d63effa2ee5fe404887c3232f411e56f80d410f9f]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 232 773 [0xa29545ef80d9df99f862473f0c44ac857d703132062443112b54c67e5f318cb3f4f307a17c2f983d0de57c30203d17c12265f0be61dc483cbe0df9df8df97cd6cc2fb7e2a65f3018592fc713304cea6769aee376ba2fc7121db696e7b82c8489a2fd40c40861e5149d86d2c36a769d699fa765ba0f33f66857b7154365e89998,0x254334031b218d1418c90c60862e431629d3639842057c1753062a4395e99e0c1b0c50a030]) (by decide+kernel)
def stopd7_43:=stops 40 [0x38d9d19198106cf4c506ba132e3a236eba222e0fc96755e01126e0010eebbe98a0b2afbe16111757e01120010e58f81ab54800c3a808122a50d5c860030eaaf8d5846ba6665917c0043b06665821f2e8089f4beffa112bfbfe86da7f0c5579e8e1fe9c54e2858008901139f]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 293 770 [0x5ba57cfc2fdbeaddb8da7cdb71f45add5dd9ad730d96e18a9483d548fc3582552bc358538e60d81909c659f98d92f4c46cb7cfea21df17a610a9d4583d3018a100c189acd6637afacd662dc3d0de00c8097a6031b209e18f941e857677535356862a4b93c0c78abb31710638431d218d14d5acc570fe70c70d4a79376870b5e6,0xd995358a11b51277a8b20d97a507aa0646506e3901980c6cd4453473cfc2fab7031a206445268d376eb582114cd8aa2b7c8318218c966062e508cfcb745f10a986f018b111ccd9ac3d105bea89]) (by decide+kernel)
def stopd7_44:=stops 40 [0x975f14c5d5d074b6325d4e6e83a472cf99cc0d0a4f74758e5ac4e6e175741d28ce8fa63e18434380d414e7c7e2a47fd457e8fd87d0f95e98f10a7c02d70c206b4f8ce4aed7c5cc235d8a74bf71a7bf743042280452a01c6a957dfba11211914697c7bdabbf7436c2280450a01c6d7d44865b7ec862add0062e10fd7]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 232 453 [0xfc5753df1dd38ffbd4f6ac37354671f0a6fe9a38803253aa2c2d5f86a8b130c7e8b07a20c064a47d30064a4fd3019292f4c1b6607819018e68e61019194aa2f7c063e4101e5f0be68e26606c324218f10c90806424d66b8e26750322200e81a8cc031d36e1b41facd69e612198b5e7e9d86384c0e792e03d17cb70de0f4c3e98,0x1941a8e9aa20c9ca1dc28fb10d0c98ab0c988e9846032621abc2]) (by decide+kernel)
def stopd7_45:=stops 40 [0x466041b3d315314324283d5831f62942a64816d50062757d52445987f0f544900f8c7cb074200312abea8e1ffe6065d0f564a3ea98a000e89f5b8b10fe1eac7c74562db00c46afc5787f01f16eb81fa1eac7c744926d80f8c7c3d6f23f00c42afaa28ff15a81662b28ae61a3c55983a4685034fd7]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 308 809 [0x78e4b86ba8af349e57fdedc998003c1de82dfd1c2a376faa2308c01870266bc134800c3588d7300617d18284d1826603ce65e9ac3d0dd4c0877ac762107d7477e5e801862f4cb05beb00062c143d03eb5e0030c0bb7cc20b7cc89e106bc1803570e6edd68e006b5dbfaa14b7c5e858e7be21d3a8848bb5b1c2d3305a81fbb853,0x7a143023dc40ba9af2359861ea20593414be6a9920c0bc8b735e4898065c8d0297a6b047b8817535ea88f]) (by decide+kernel)
def stopd7_46:=stops 40 [0x1531432430205858c0024511f1f8c10fec94018fa1894db37b19980048ac3e3f17e3fb82fa0024491f1f54d07f54d048c8347e318a3ec5e854c90d7c4082a8f00c5aafaa58fe332e11e44101a8f0117a83b78c88bb4bff021daec5ca45ba5ff8182d758ac8045aa141dba2f800db55d51f241f5b62b7f]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 271 816 [0x4c0510902c25c281e389df20c3e8ee090240b00f1754c5e801865828918407c00618176f98b51df2aad42f01e2782e38ee0877d60193559a16fe10c9d47620a4ca0aab7000783bd05bfaa151b67aa33d1c44786552ee688debb78e6580a2d1c47bc725c35d430c2fa305413d7a384c308307a21deb027acb89ac8771c2fe2618,0x26b5b4583ea5be05c8a2262198a21ad2d02b7a072f]) (by decide+kernel)
def stopd7_47:=stops 40 [0xf4c506be23659d3f81a64629006374be1122ff19c08373d38a9c50e4870205c2c69c635623f80107c1e3e69ff429f00d744ddbe80c0d7c4dd1fc42c68f00d7443866d30d4df002091f8784aa6f017987c8606fa2ba9fc3ad9a0a3059135fe0691fe30d9198106600123e8f9f]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 276 831 [0x60540b30883a9cd3841ac4d5c1b1c261328ae5be0b934c1db1a329189e0b7f4c9c4b7341650ab7343d3544602da980be2c1341877c265f0be9e2c581a1e801c7102cc00607e8618a80fe00edc3827682b380188581b5f1c40bb7f155bf1c581bae1b8644d3d25c56f9782f649e61ff07a60f42864209705934cf01f08164c4e6,0x70d0734062e6d5d1a56334874d3c0f41d7e2d187a61f427af5afa1440b0c8c08988176fe60c49ce613c0b0f0c2591ab934c21b2632f1a2]) (by decide+kernel)
def stopd7_48:=stops 40 [0xc8237c13f8027c4fd5453fa408df0027e50f87c5ff823f800cc9895cc141233e8f1a23f8037cee5e2eea9e1fcc2c70fbd0c8cf28afc668ee5521f699e32d5f30a7e82100e5447c4446088885e42d50d050394fafc649fe31c7b0fb0854fee15d7466a89e10ec7ee860b02256fbf74006db2fa89068fdb]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 277 827 [0xf2fdf4f3f4ce3c83d44f37ffc1531534610ef59835234c776e180351289ffffd66d8e3b88b29a01a910a65b8fa203512644fe1ddc11842afe9a1a477c365a780712cfe9983aefa79f96734bedad6358b705611fb70d3c84c0d04d4580d38806806a130d3497c33f21a61d619f10d2c86a06a130d2887a782ca1a490581a5404c,0x35623bc1a2d0d549ec1784ec3f05983d2df07be5a2d06a840eaa5be0c0bbe5b952686a843a37c163e84f5a0f3f454c0e9d87e0b04f3f4c0a9e0e7a61e8ed3c5aa2a81a99afcc180d4c81cc613]) (by decide+kernel)
def stopd7_49:=stops 40 [0x3040a1f13d531431f7ce840b1f26d00c74c14fc0132c8d54be4026511f0fc446057c00e6b1f3af4be018ed8fc6984ca5f7cf3083a6af855afa293f488b8b2f6d0a8a7f0c898322825aafea2c9fb44c27f9670bea4186391fef27ee8ef2db97d28d1fe2230e0df]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 308 855 [0x85ecd3bfa6977ddcdd1c485513ea53118b713439f6052f4e94677b4d76e4ba06ec2820a7852e206ee38835a56f1cd510aa277133057143038ef83d15497133c3bac00c19a17bc14f01d779ded2bb2a678a1e94c3f0675106d60f4362a6190732fc34711b04839e7f52dc30fa67e5b8fa26690acd71c375198b597a1b4e0841ac,0x3d14ba0f4a61d5c8d102da2b75893f9d443b8e2d53bcbddb510842154e71ce71dd300edf027a198a9e54d22f44fef0a7e94c7d29]) (by decide+kernel)
def stopd7_50:=stops 40 [0xab6ba298fae28d6ca75120c44818a3065cb404fa0c3d191d2f913b0aed131a18322c12d6bba3032fa26456ba77e97f528004db1f48728800c86afc6e8fe90aaf9de8cf28e16e8064157e36c7f3bb22838e800c7eafc6c8fe55697ef29f00a748953c028a22dc7cba018f55f8d77f]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 283 857 [0x1b013a1a1af9775ddfbb346cd473ffe60a650f82660413056f4d09ffbac1e8df97a531333684ffff89e5f354a71c48efa86c0e8302309e9f0425531840b989f53239a7ea251cc2a6ed4ba96f1c46c11cc3d2dea239a7e3987d354d1c49e1aa28e77893e2a89e1cc2416f53bc1752a82752dc668b70d82c4c2dc5ae394c5ad530,0xa882752dc42051c0f1c0fa601b010d74c0f5035f25300fc80e50a61e0838b4]) (by decide+kernel)
def stopd7_51:=stops 40 [0x125331587c7b08728d7639d239480471a5fb853c9358f8f40c1a3615194647091848949ef3e81192d2f851a8c0b1b26800ab6ba15a57ce29f2823ecf48749f8014c7c47d3ea450032e2866e7cb600a755f8df0fe62a327c463056615f55f305167b429d47f0c1d6cbe27289adb248df28884acfdd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 350 865 [0x4ddea60f4975aa486530ea388359cf4c3d1ddb9829bb12b71f4c0ef1cd1c678d2e1e8a9878716084083d4a7810aa27713304150ae1c661907e4f454c0e1e94c3c730ee0a9ea8a984beb0286ba604f0840aa1b49f803a7a17bd1c4827800d0ecb70e0ecbccf725823627cb71deb00c5d4f6075de77b4aeca95e038333020982b7,0x60f4b730fa24eea5ba7a1b32b0f4776e47cda77ab4bd5a6e81a287874f1e36997936a1b8ac0fd1df80a1c18876530e16a2a86e1443b0a75320ff17a531deb0f4a65d8272fdf51dd30dd143c3bba78ddb]) (by decide+kernel)
def stopd7_52:=stops 40 [0x870a56bb1e291de91da37c06a0a53e3f1d61fc26c2958fb2aa5f7014ad7594d2fde63ee967852ee6baca257fa32331531431f08153a02931fd48fc0360fd3e3eab21fc007eac3e3f1d23fb84fa00931fbc9fba0fd5bd55c7f0fddc9f593c9f00c9aafaaa87f54c5001ad895a055a7d58a0048494fdb]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 214 880 [0xa801861f440b3269fa2c2c1e8219a38ef8843afa841868f440f470c38e2a781430c09033bcc1e89666da983d0a190b2c9662dc1e8902d65e983d30fa0075305299fa00618b702d497407ea00750438e10661f4c14125660a5bac05a8ae07c3d30aa0075f98281d6041deaa641843bd668e61f4c1e98]) (by decide+kernel)
def stopd7_53:=stops 40 [0x5b737d28d4ff118c1888eff060e49bf201321027c7bc0b150c6e413f8a48b46e222bbf019b41968bea47c8fe58625a8659789dd7ec820c2de1468e062d3eb645891ee43131ea97f821968aaa7b5ed5bd7ac8211d466d1dc50f329eb86fae97790dcdf4725195e027b19b2ee385ed9fc798ef20384ecfbd]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 165 780 [0x15bac9e070df08703cfe1ec96a7d82d0fdeaa2473c1e3983d16e6ecc241ffe9887691ee1f3472981bd905d3b4241f8b0c0eea6a81bd10f4c1e85fe3f43606f44306f243d0bfd1c0de08616b25a57e1bb93472987a331f4c1e9b492d1886ac4c6d5906b41cd1c58b8bcc3d4a62473]) (by decide+kernel)
def stopd7_54:=stops 40 [0xceaee9269f9e19de40f057d9050ff782e597a4897e4123d7d9030fefeb5c4192024e9d107bd2343fba55f799e85cb1d6e66dbccf5d0c9903e6d0b9278405f54e996d37ea1b94fe3fc7f70372bec7e8ff793f74778dcee5f63ec3f9869e3a6c12d2cd7c9853f9670df520cbfba2058fef]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 159 892 [0x307a68e538e6b13f1c5a398299ac4fad529cba0bebf3542ff72e8a5fac843f9abf17e2d1c563fcb99594588d1c970ecea68e68e1b8333597a61f4a627d6ccf007c198b54c5e98bd34729e0c1aa2970c5ba7ca1ce74ed76dbe57b7cadd6]) (by decide+kernel)
def stopd7_55:=stops 40 [0x8266f2252913d904cbe89487f3376166a97226f6622bf98797e4089d7d90d00c7f8ae909ba3f30b3d92e207dee42c7f20596beb318fecc28fdf7a4decfd26f533d4992fc81c3afb2123f9c297d14cd44157b69074be77a77902c95f597c7f2058ebeb2e8fe92e411f86587ca7d4335897d255c23e922090ff3]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 189 895 [0x51f4c16a68e1720e63bfffab97abeac0ff677fffd4c4d18bfbf32f0e2a89e30e25608b71a07c4cd16e3639b7ff431a541d66ffa465fc69baa24f98761d54f653a8901f0660906368e629d4c5e8ac2987a2b0f4cbe85fe1f4c21da7ea200e0ccbd158530f4d519a7a1b0030c144083f8160]) (by decide+kernel)
def stopd7_56:=stops 40 [0x4058596e8011b8f8f91d8feffb997fc0be8a3abe18fb97d9171fc674bbde63e172c75b933c00c9b1f49dbc87e0064d67ba49d46f6421ec26b33cc2de1468156beba5adc093a7d7478eb5c8a89130fe80832f55b23078a9bd0104fcf1448887f0b15051a8c0b1b6d90f5fce653e989840fcf]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 277 860 [0x3f044e3899c716a999e1f45c1b1cd1cc1e8b8b429ac530d1c49f10ec3873ab0f4776e2b045b87a61df7ab307796f1cc574d3dd34842c53066b54667e8960a65038422561bd90381c2100fc7614d1b354a63b046e191b42b0f1c42b3141de5c0e1e984246d0ac394e389f0c3b4f80734710ed3e5dad0a66ba88394d3b52f53bc,0x6e26a070c4c01c2945b86ea4b870a4af340691f82d9e25d63777a83f9af5098b07a60768]) (by decide+kernel)
def stopd7_57:=stops 40 [0xc09bdf96017302cd001995a7c8dadf232400e9a788690fa37ba2cb7c0086a3ee08692fa3f8010c3c22d6712f5bc51d4f23159dfb431cef7493e9b402be2087d0de21ad1e017123f4b19d2ce0187886aaf74baf1f1ac43527c00870f08b56700e9b1c3086a739248d8cce533918ae32418ead201d31f10dbcbf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 385 903 [0x6a5d057c7c3d15cb9a986be807fa84c29d4401f8108a782980072e2039b634d62a72e2cb2e2c46057af97821857988f997b466138e00647c4b5e0260063323f1c372fcd70b8099b87a200ea7391f05833c0839d47d1973419e1f4485780030e71028f820678a1ce2a8911f1fc0df06e0cea1b8fa333097d19d451fa81c67535c,0x54260b40aa2168f94c5ac582d653360033746aa6b598c007de15f82be996dc00c7d102f4c8fd78b2d7d307f0f48fab2f41cdc9a21d3d6e2af058b47323726a32d5f1f168198ce001e0e2e3f4d057a35397a83f9558776e868b07a28fe05b473051600]) (by decide+kernel)
def stopd7_58:=stops 40 [0x1928533863b36a3e80d448f87c3335a677db006b8cec90a3b871b0405859911400331f149fcc2be02f523e3f23e1fd9a540199d8faaf97b17d61f0c4af1f8ba49a3e78667803c14be166a78cea67017943c905ca43e6349147d23cafc8eb0405859678061eabac08b10d6cef043497d998ef74466e7]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 278 910 [0x48f47111f8535a56e1e9ac0038e223f51085800310cd6286666a9ac322687a28e47c48663e80182c50d8b047e2c1e88c0cc4a3e0998fa0b04cc3d347c317a2c3e8b47058947c5aea208c1530a6010c482df2af1614d75168fa043083c0b60c145a06418a982af297a1b8acb5e1ee240feac2ec68a9d41fca6eac7f1783d09853,0x54a668e68e2be205e5af54d5160f44898b02028b58fa16a2]) (by decide+kernel)
def stopd7_59:=stops 40 [0x19c43f986b19bd21048b1f4009f09523b49230fe0025547c2b5838d002ce5738e0014e2e442c38cae01c1c5393cc1048fb1db0609566700d4f9304331800cea6376c7d98a6e73154c4245e30c4931f38ae33947338498fab093f00298f9c25f002091f47860954de993c8af09564831d9b4ff9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 477 921 [0x47caafee4d2ac5fa8e630e83017468fb329b8aab46e5a3f96a2c180df00197a270f410c20c30cbd10387aa143cc315cdea386e9787940034179061e881c3c520d9d470dd2f2850a1e85102078a9d3b30a8a1ed6b4a5e9d0372f410c101ca205dbf8a0866183d12c2058605510311de81618fd2a80030c14fd1604cd0ed4c1e98,0x6b7a8e3f2e8589a38cdaf2ed0f5f1fddc65b2e17e1aa6be3f87a6e0c173e23e6c4d3033c206c1a7a20c01ee1901f44dc6fdb9456f8508328c19c1938e14b7f170623fa189082dfc1bcb5bd164903170628e14b7f2b9420cb53270f0312c8e69a26720e3ec1a028acb70deb6bc67800c3d181d4c1061be2d477c0ea6020c37c51,0x5442f71a5f441c10840bc99e2dec341d9da4621b98e5d3315f0394b7d5798d91a832c0d248c447d02103386280]) (by decide+kernel)
def stopd7_60:=stops 40 [0x1a051f93117d9fd1ff0978033b47d9fc5f67d13e009c441f0f92f1bc71d00251a0b0e3a0031cabe9463f881c747e4b45f00cf686791b143e16617e95c40f6a0033ba3eac62fb3aa003cb47d9d42f803c9107c1e1628602cd13c95c935b92b53df759cd19c55f92953e49d2f920c55b60249505565917c7e492d70051adf]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 141 954 [0x8e68e23bc17830fa2c2cefd1cc7e9a398fd317a6a94e39aa61f4d1cd9e98bd301df93f40efc889fe62f4a71c451990ef5a7a256f1c16099c711c7513c6348ea6052233bd60c2d76f51246288e3980ef885b7c0b0b16b]) (by decide+kernel)
def stopd7_61:=stops 40 [0xde53e804a76ba626bec9aa0035d106eedb559d3e803716baaca9f44058fdd2cc3135be00429f7025ebeb4683790fe92ae03e4f8fa00430ea1aac65d33f37a17a19667a7cba86ab12f99f97e17a67a8be0032dae99fafa67ae12eb4290068b41dd9657da2c3fa528cf801160fa1c3344a33eab0a00d0e8fb428fe01a0d5f9337f,0]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 218 960 [0x288a80f8fa5bd4cfd3d33fa96e0180862c5be0b16388df143d0dc032f4b7287a07c9d1d429aa5b82365b8eedea7d8ea3382d9e16160760803f0281fa9aa204006af9f861f4b72f4360061835445be000c3d35400c97407c44b2db82d5114ea21df1fa2108171cc183d1548fe0c9e8832d1c5816a9ee18]) (by decide+kernel)
def stopd7_62:=stops 40 [0xe22f8610d1e0172adf858aac527f30df0bd5cbdc9e8fe17b27697d2151f3bd33c02bacbe7e964abed224f80575974fd2c737c024ba3f2721fc6f44287c9bb0c4d6e8010c7422d7568d4fa00335d7bd14becc4ba18436d5cbcba68f6189b066d8586c18b507cc057d00e12a4fdd]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 186 967 [0x2a2a88cfea10618bd2a8447c0c30c20f440c362f4c130d535d61f445bea8ecbd19d7a531f4585a393fc16b5470ea6066d02b7030e4341a38ea3021810606187a2060cd62dbe3bae6e1e5000e39906eb1499b943d1543758a4d1bd4cfea67f9fdb8e87c0a18c5d80b40b533f0]) (by decide+kernel)
def stopd7_63:=stops 40 [0xa7c67104e6a3c01c2a2f9c61e116c9d2c5816ec11f6257b2f00a3c51c6c7c4f0c136c36d4a1e13693e01b082cf4e0f09b47ed842569f1784d95f10956b3db21ca0596f80101e67c3e5143f84da4f806c203cd383cc34ca27862ac6b728640120d0591652fbeeb4ba349abf28267bee8069557da4c3f9c58c7e4fc9f8014b0f9f,0x8b6c79]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 283 973 [0x95173bada8edb4a2a6053666b0ac1db6e164798165553dfa8b4705991c697a00661f410c4679aa0061e9aa08668e200ca7a38ac4218ef80df4e213ebd3bc0074ce7c8123182e1182d469a211d93557aa92f4f3c7653550bfa99e5e8842354f7c9d30f4d0c307a6120e71c36ce388e79fb7a3bff4483940acf00711ba166f4286,0x28e257d58fa6a8b0145fbec1850b51c3285109e9e1e1697dea615f461c7aba850282c9ea215]) (by decide+kernel)
def stopd7_64:=stops 40 [0x836080b0b303dd8c18d46a0096ec7e54cafa5beaec7c6f2a23fc9bd40126d8fca7ea57da847f009328fca68fe70e9296887a8ada8ad637c0360c53e5b4b32c87400b1309f5f43d0fe20260013658f8fca487f00d3ec7e51c6f84d900b121d1f69d4be96ac4b330405a1059a00d36c1e1163fed8fc7]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 232 996 [0x21081796bd1c40b029aa2108178d863f4c205e5af07a3382c4cf00b2f4c0b3dea60d5fd448c0aa242e3981653a98a68c2a6708d464f420c453030c3d1034768ebcc021a86627fa94ca2867388a6b995e0c1d303e5f4eb1c70a627f40a9a7a178c102cf3022f194f471234fa140a7e858e14c9022b1a593c73df37bb7ab]) (by decide+kernel)
def stopd7_65:=stops 40 [0xa63e23e5fd72db641e29be01531b3029a93e2230415f57d50c5dd3fbe79857c517f203c53fb55a3ed526f8057598d7d0059697cc117a279c61e16ecbe630f48a14cae62ef07c96d4e9135caca5714c9e634748a0cb83fcf98e55c31d174316935b6a14955200d4a83bf2cafb5287f01a855cf9f]
set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 218 1004 [0x133980f15c408bd0387ffe6262ba2f4d6ee1f51d8fa078071c26500ff1aa2bf18da871b5376857e4c38c695f9c8d3053203c3f1d85a8b01e3b1f4408bd03d4761e8efa7a335f40f1d81501747e9c17a38825c09c69fa88161f840b30071cd7d5102c3f1819ea801868e33c143083cc0ef92af2d4c33460f442a60aa2a67e8aa6]) (by decide+kernel)
def stopd7_66:=stops 40 [0x98afaec0bdcb0856f00c92be26e8fe03035f1374bb421f97f0181af89bafe8f65729de5757f161c097caedabd1dc21512af80c0a7f409ba3fc044e9f4aec4b51dc0168a9fd0d5a87ec84e621f5b95b1fee14f24d63e3d032617ba166912e546052da7bcfa04be46ad2c28d46058d53ce3263e1da214c847cfbf]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 316 1013 [0xe0ec2fc3d30eea77eb5477a8a98fa131dd4b41a1e64e81952865a61c9ab35a1e0937880a890f9c3c76216161f96dc41ca1e81e50c8e70e4dda0f4407f535c43b2f879403f10de13590ee9d44e6405a61cecda4d58ed0f8e2401e61ac090b038130f443b44d1aa2a88269d8219ea2dd9b4163e81e1c1217388404c2ba1f2b00e6,0x1da1072751060dad7ff2782fa107265460e14f5cc1b5a8cd2a0eb17cc0b00cbfff06ba00dbfffe0ed020f4c3d305a76e7ff1f4405f4df930761ef6]) (by decide+kernel)
def stopd7_67:=stops 40 [0x12d20d078d3f9e7c057e59c7d5ad68808944afcb287f38a7d108fb0dec9f8014c7c47cbfae6b61e289862257d531429b00198f8a4fe66857cdec7f5cbd878a7f00d66c7cec4af80d02ba7c3e182d629fc0187a3f2c61fc00664c12d4ae44e57d5314006b6272bd895a055a7d0019afbdf8ac0ff]
set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 274 1030 [0xc5b1af3b81f861c078038e22a8b3681fa030f4765e801888f110617c3cc314b68ec0f5f40e3ba84c03963882ba1ca07d42a9a1ffca1e1e81d610ec420d6190ec137ebbfa8df97cc02cb06aa62308f31b1c51c6781982661e8843b0bf8e130a680f6fc20fec6a7717d61ea534be206b05a85a6aa20faf51060f28ef153ea2b87,0xc07c24f9a389fd513e1e8510c3813070d5c3c80d0732704202615d0e210061caa060f0e1ba1cffe62]) (by decide+kernel)
def stopd7_68:=stops 40 [0x1ff730e2a7f1a91fd47740d157984bd4de81a27f2de17cab5428e31f2d347e2859587cc2cf98a7c533b989156c533b16564c68b8fadab98fe293f98afae2755ec85c7f149f8b2a4c37c2dd227b149fae5ec3c43ad154c030f9a7f149bae18d4e634f2dabecb58ee54246699c527f315f5c276fb]
set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 267 1042 [0xe07c710ed0ad6b0480e1e8a316147122fa81c7d10234730070588830d1cd1c408d1c0f1d8b587a079ae1a3881180fc83c35c550bf2cdfac079ae2a85f8299fd34710798d741e9aa6b973d820f16b982f46127d6b98d7553080e1e883a56e2b8d78765fe04164d2bbd235748d05f5a9ed2fae91ab16a60dd0216a94c354d6646,0x2bf35c30215c7307a20f4318fa60bd3e2]) (by decide+kernel)
def stopd7_69:=stops 40 [0x110a1c45f0c21a3c035b1091b59029f6b9323cfa62a62850090d7d527f00203c4f81e28e543e1f3045a93c50fea3730b7bfe851a2baafe156be8a4fe62bebb32f6e666b749750fec330c39f2f8afafe76a7a69de5cd7f7df3d1cc815f41873fc6a5ad53bcb8e64ded8f46a35f397ccef]
set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 238 1045 [0x3d0430c5a8aa087aa6bac50a82e287975dd40c8fc2d197206bbcb9035766018fa77a8650fa8ed7b2e4e9c447863df8e240a3f00c9e8e131d852680df470b46a1d801eb86b8610c3d34709e0f42783d09e09e31907eaf15f5ca8baa006b57f1cc8f777a38ee385f40dab542fa08d056050d5113485657e09f30b0fa22690acafc,0x1f4593d3bc178ba389c4331899511fc0188]) (by decide+kernel)
def stopd7_70:=stops 40 [0x6ea8d769ecb35400f55adb5ca7b9cc0023ad6c84525dd7b7415ac38ab719d4ca7d600183b4fcb671800531b2214388b6004345860bf66316564c5b616e4eacf7e98a98a140242e3eb6d7a0dd435d8fe00f555f6b91fc2b457d5392172ed800c1da7c5f38c7c2dd9d8014b8f9f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 379 1067 [0xbdf619300f4adf3022850fc0c1781142879417841e8a0bc08a7782f27165450f2cffa0c8fe44cd1cc92b87d40f35f02417863258f635ea985b54d7a38877ad1345e9ae5c98ee388f25a1c76841c99fa4beba9af30751640cef70f0512f7320693864ea778075a03325de1e1e84c28504050f0e0bc083c35f0130a1e53230705e,0x2f30d313406db4aefff0dad7ff263e8b7382c9eb3f4261aea6bc0a5c4cc15c2bf0fa8a380188c4b82ebcd79a0afaca97b42efd5137ebbe9c060b120030f322434200f9c58d879902a82c1c38e6bc186386a830404cc819df61e5a1abe2ebf50c]) (by decide+kernel)
def stopd7_71:=stops 40 [0x1295f402bfc904265bda0c924c2528fe718f85bb3b00298f9c45f0019c3c532f982121f278a4fe6102a2f800cd746ed1ef452fb312e886da192a0c252c11d2fa1930549f1b633020d92f2c29f62bbb03b58102a0059ad840a7b00c1adb5ea35fa10b97b00b8cdcfdb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_71:stopL7 stopd7_71:=stopg7 (stoph 449 1088 [0xa2e8ea166d2526c861562a74ae32c1a164f6978b274a632b9a530d1bac93a07b05c50f20f5dd58a1508e32a1a5d2e20f4d71082614308f740b46b307a107cdb4420d75359817b1af07a007ac11b2a03cc7382ebc42beb4f4d66a88a6297c0b0a0afac4083d35983dd02d1acd52bf2620f0420d61e9ae5cf71c2f30da8ae2106b,0x616ad120e5a88181f81132aaa17e0f44082d5a7e8e186166198a14b46820396a28618030f46b18168d0f4447c1830c01afa16ad121c3c5a88b5682058e1e3f4c130c6182060a1c71358cb76921cb2d211a26b242c550cc5bb49955ca463d7743ca001d51063e982d5a30721cb0df0d6bac520c2d5a860f4861e423d774a14297,0x200c0a858038e086419a398a1e98a093e050e06ab81c0f860c433850a81]) (by decide+kernel)
def stopd7_72:=stops 40 [0x86d2192c1296f201adf26084cdadd064a93094b3d806b3c9820c55b4856a002db38c00298d910a1c45b0019c2c532b982192c305fb318a677308158b60033ac8ddb1f7229bccc65910ed2192d061297023d823aaf21930549f5a442451e015de4820ed4c192fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_72:stopL7 stopd7_72:=stopg7 (stoph 377 1125 [0x4308c550cc4cb8a5630375baee983ca001d51063e998390fc3271ad7406eb43148310c1e90c3ca4606eb75dd3142850f490f430a558d20da6864e8a15832f16a519aed2a4ee1a375423355b9385c5273fb75ddd93a07b17143c830d777142a0b9191af1a3032da1aa202eda4bcc0da93fc00cc300c421a1658b512162a003c50,0x50f446280600623006144600c04320cbd327a62b7a6298425a0541da8434c8434c00618316a630c05a07514730a188a944650f166eb543d5313fc5511bcd80f00309a86182ea2a8ca1bcd80f0504328a397a3375ae1e00c58087511bcd80f14103b86f3603c50c5e881180fc1862069438e486423291a2682ec606fb]) (by decide+kernel)
def stopd7_73:=stops 40 [0x85eafc655d514c08157c34c3fcc0b750a47c2b52fc66aff8c18e0769f2fbc00c760c15ae3609871c3df878ce1e1dee0e106e7a71538a1c90e040b400b387042800328f4bf15e2953869817e7c4738614c187c30caa87965b6014588ecc5600eca649c8fe9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_73:stopL7 stopd7_73:=stopg7 (stoph 452 1167 [0xb0aaa1716a7d8da36916d4efb6986a710aa1707a6462988310ae51430f21da3b6da51a502f78d0bc4751033ad219a9da6ea51a2137a16398a901285193d06074344ebb5382ca9f05a29a02a1282cbe1b88c28794df6e3f4d5354e0c34719e040bdc302c9b3c0aa6102c327a6000c453d51202a0391ba7f800661b078309c4646,0xbc1d8c4090b0f4c503b1d4b7cf718fa60230943b193d4a3efa91d45806721c3d1a54e3ef0f4adf300a85204aa16a405c23118e3855118798c8469f2d33188306631083d3d460855300a840a6a86230402c331821830fc0d44750a10ad3e1b8c466f3188f7c2e1f447bf1c2860f4c0aa6102d0aa60f45a1a239a2ef134287d4c0,0x17d18420e4ea20d519e04823e35e5534725c3587a079af8300680430f0e0]) (by decide+kernel)
def stopd7_74:=stops 40 [0xa63e709952f8a2635f47ec2fce60014c7cab50e05ba0b485f0ad61f8ce2ff960c703b4fc3e16e4eacfdd056b0e28fc6717547000c2a4270711f97d2fcb4d1f7db3d737c0361a2d85b8b2a8513e442afdc53df5e327e41832381a68fc53034d2f983893e5ecdf9885edd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_74:stopL7 stopd7_74:=stopg7 (stoph 386 1203 [0xce60430f0a0759c32f4ff18fa62e08c69528f16209918da81c7d1d9df81079aa28e61677ea9811ce1ae902b80dc6a2154585d451cc2cc841e81e086ecd9a5d106eca62d61e8ecd6f8aa143542a10808c20841ac7d10ef5d4297a4b86b00342002308841ac10c3d25c358b32107a0785766cd2e8aeca62d63ba84c038ed08393,0x7e888f8006187d03d410c307940a1e8aa2b873de40b8134815c382e605c7e603d18bd102d1b31df853182cc08641a415a6a9b0348a1e4837214c6348c816c709e0230954c64edc646b6ec647b55ff7b7c0672553193b7191ad28796fe41e9801508206da88302137a655102c2031]) (by decide+kernel)
def stopd7_75:=stops 40 [0x22d4b9c63e1164cacddef498d3f79f1fb4fe605055ac38c7c22c2dd9bb5fa3f97f6150b2f18d62b485bb377816e42ecfde7c5a510ed1ff461ef978cc7c3bd8b841b3d31531432430205400b31f8c9baa408147f71a7c66aff98306716f8afcff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_75:stopL7 stopd7_75:=stopg7 (stoph 417 1210 [0x5a11aa15ad0f5302c1330aa82659c21800c903d4ed48302d201328ecae60fa984c82073099244c535435201320d4408bd038845e984c722631102629e74a992e0b8fc131082b8261903c061bd4c219303954b4420c0b4804c2387d30b32a9ef82420c26090fadf08fcbd307826090230b3870161aa257307a0387940230e00f8,0x8570faf509e426a90f0e6fb720f583d160f42755503e1f4385a816054340f9470e26ac08569fc07c7a201b8ba1e392e17d4460d74825c1350ab0e8d7409a640faa1c6d30ad3e60e468aa6688970e26a1134c81f09a44134489a0439caddaa604cf393e53c8e6688382c4ce388f131c9880c0150898c6a62f4133486a98154c20,0xa844dc2008444db226c104da226c90e6f37026c141551f8513404d7207e04d835128fc704d62183c4d7209ac71]) (by decide+kernel)
def stopd7_76:=stops 40 [0x6da871afa80d20f96ce040a1b146f800c62e7cae15a97fa34f8cd5fd314062c7c3a15135f11b2ce9ef85844575c006e07d7cc6406680608946c50002a29fe60d1fa20b2e30f7cbc663e3cac5c20d8af6cfcc1836076b034d843aa7ce4666ef0e7e53a147034cfbf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_76:stopL7 stopd7_76:=stopg7 (stoph 548 537 [0x27690e2b89e044e5227090f087c89de44ee21313b4d40f7c878afc7e85809d86df012c482759570f4c4ea2274913a089ce44e6227290f788821e32e27210f0874870138c809c46a09c240f74a54c9742d027010409be43c570e0aa33309624c070b84d52300d27920e26f1c2184d806870586010448531165c4dd214383303e,0x7141f890f88a13a089ce41388a1011090e090a02598a00707a22627f9678765a259113f8827a913c4870f84ea89d968605896449b3d504e6220790e2be0b13f493013f089f64570f013e889f244f8231ed136889ee44f6227a92660e1f810f8084b84220280f427a11609e6415be1c4f23821d284258915f059ce4c4d9384f12,0x3b04982022091f4c07049730137beddd96fe130c88496233e02cb228493bc1783d153d510a10410a0e41418e107481651088c898441059275820e95833be0f40fc871da28194027d1c1c162829c0bcbdf136cd41408827f10c90a084589f244f8209de7132989d444e9209c64381f8222351271da28190502384027b913d8827,0x44a78a1c4ef56fac071284aef0fa8ec1320d41434825011f443b48be1e20f102d02112977154c2154d1c127c87a6127894e39861da098e50ec7d1059e4770c098c4bd19d4c071274aef0b388a165d8a18533c26294849c2cd77859a450a2ec22520936450b228510eec94d0bbf09346989f83824c9067de1661a6ecb7f026214,0x4c92ff3412888be0f0b]) (by decide+kernel)
def stopd7_77:=stops 40 [0x31e9aaf232d72cd9e97df75b352644afc660779970032a58f8fcc78fed964f80399498d131617cb055add00d92afcc48fefb6d8e6f809874b615a4632afabca4c2ab7f9034d1f9af8c7ad50c10ed74834af8fb9d70018304f87818e2a3e1d066a83044a802c0a141c45f00187bcfd7]
set_option maxHeartbeats 0 in
theorem stopl7_77:stopL7 stopd7_77:=stopg7 (stoph 248 1187 [0x254f014fd10ec358fa4b86b12e888a65dfaa143d3099a404b72050f4cf183358a04e363884850c39d2681f88968998443b02c714719e132c803a428beb0f749a5f0876ac55472b8d784b925e75df2a312be2c52a3282144082879c4334745b3f344b82498f14e91899444532741bac211ab223a10a1a417ac7d10ef5d4297a33,0xa9aa33a9a993fd4cbe8b17a4fe9e985a38b0fa2c9e8854c7d347300758059dfaa602a54c7d3058e]) (by decide+kernel)
def stopd7_78:=stops 40 [0x1fb44256f99d4da546a00972d3e66d6f99953e65cb78030d3debd00a5a6f544602052f9c47c88d370df44bd40e743c54fc013e8037d1c401ce9fca8c800a5a17ce2c8182c00c0899f03ce30020607c7e6547f6d5200da6afcc987f0b13051a800b1acf30da280b1430982ef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_78:stopL7 stopd7_78:=stopg7 (stoph 492 1297 [0xb53b88dc10542b0f1cc95f05efe2b3890b410c0e2e2e38cc2b38db3410f0717efeba1a1e5efd803e153ba1aae5c17b0f4cbb01d5cb813a4553583bcb88c2353c2ef16811ef8fa7b93661801889ef871987a7ba7a7be0b26ce38b1ef82c4cf089c7298204330d6204fc716551daa660f7c0aa210eca608769f30b1ef877de2578,0xbc21be9e1778b2b3a625ed0a5e1f944008444ad16a24f8b00fc3d3df565e4634f40fbd5a602918ca687d354428605b7cc94304e1e95343fbfa38ce0304f9b968717ef81faf0696a1b8aca08495a01c1b56d4bbda9c009a3af920e5d77341600f48da85c35cc201b885e1f95587286e9135362d35d6d4f4ddca5d2d0f1c42a8d7,0x16a1498504e1369a1d85d78e5303f0a21d8b59a9cba1d800c954d6b314cc3b0fc477e304e5fbe987a3bb70fa85f95870c3bef561e9840ca01f993]) (by decide+kernel)
def stopd7_79:=stops 40 [0x134ea1ff58b6af34a3d422dd1e69f33981ff44fac25e9867cde113112fb6ea1a09ecadf3461fc3bcac58bb6da3edb2401b5d0c022517e3303bc00899f179a10fe226162a1f1981de01a3aa408149e7187911b022d9386fb12f581cec3c565e01879c69e446c08b40d9de200df536301cebbd00d1a2f3133ecf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_79:stopL7 stopd7_79:=stopg7 (stoph 442 1325 [0x41a85b8629a903d32f86d4460f4429d15841efadce77878a7a458587e29a1a629e10f6f8a7663829d10e1b8ac14e49aa65954f7cf70537283ab409834117821d8835878a704360a6e6381c1316804e9705b7cb47629b1a60bbc3829a90274d314d09ba4f8ac38bc299914c88a6250e13414c0ab0fc01888021114bc943d098ec,0xfba4b1a85322854c3ae1d5a15348beb8a9852d68a6241be6a877a3454b22a510fc0311152482c1c5482aef6687a07a5cd05cd73540f0bc3f151cab0e8546204e9374bda29816fdac185ead15148a8869e009d2ac5432af66878e07e14dc068d4b446e081508e15874842a091500ef7d029d905393853f29d34c29c1100a7c727,0xff042055834cc02ab916c1d3bd3a8ea42311f0bf1588c3ba7a196eb8e2c1a9e0597d347160f4b701558c065e8a982a980541351d8cc54025314fc906b5879877934f7c55620a7c4a67be3b3df40a9e41538d4155482aa1c0a6650a9a4055322a9112e6e262d03151880aa245502380d0f4c3ef36dbe2a790fb5c566e2a7111ef,0x23890]) (by decide+kernel)
def stopd7_80:=stops 40 [0x602c16f63e98ac3c7dd400305808354c3edcec3cc258112c1ef5000db6020d8fa890c36dcac7410171b8d87be6c3154f803db61b08308160c5d8fb70a9d00387c66041b3d3141651f7611b10e1e27e5947c2c222b3b00105b8270fcd6a4d5aaf3528fe6dbe17e8ee116607fcfc7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_80:stopL7 stopd7_80:=stopg7 (stoph 392 1367 [0xdc49a2b0915808abe715681ea008670ce07580432816aa334080433b1368cc5742b01a89ea3f8f9b3834cadff7055c207004325b97cd157c89f08b63f8fdb38b564adfdc156c81c2fda205855060301b2034662055e26007822ae9305b0936416ce4d4b983382d657af01e082ae142ad90f855a352df4719e8e68e7be2ac92d3,0x688160ad26a332d5b06360d6c74d9b1a0b15a08ace50acc4347165687a60f426072ddb07348edb36b4c55a02b291f44804331c1590987d30ac8401bca107158ce1205c5a2a9840bafc7e9a39123107a645c34171cc3e9aa28feab07a33056235367edb8ca392e2ae90e5d360f691e366e68077f9a33a98665db4e708363d6cde,0x2f4269e8abc120f873502c97133a95f1c16a98573440b0c99e0af6c12d829b1c3666682c56c28307a438c26620dc02b59a82d53a88160cc02608ad64b36c16d8e5b34b4162b514180b4]) (by decide+kernel)
def stopd7_81:=stops 40 [0x26d501c69d1232041a7a4508e85957c2658f88df061634b26f801c90993e1f39f4fb36660010f3627d75324770efb899d10c8225bc53f860aa434305018abdb7782473fb7687de935ec375b0dfd8e898ee3e7417371ba587981b1f37d61ef9d08763e31ec75bae0868f008020cf9f]
set_option maxHeartbeats 0 in
theorem stopl7_81:stopL7 stopd7_81:=stopg7 (stoph 284 586 [0x1568d305a37ac13ead78db519d40dd8862f4b7307a53d7ac3d1183d30877af08762d69e86d7d317a0ade638940ed30205b240cc4200c8085e84c12692076d497a647e22ab2fa61f440b0c3ecd0158882d604ab22b7141a381a79a8ce816cf0095843064817be816aa33320e2b69178a1e8bdf43ced326783d163df1e76a32678,0x55035335f98fd0d8e93415c8e106f95e3e8857362ae915c48ae041083582a9541281ef4610ef5ba4d8ff3b35ecf1b446a66f58fab455b2855c2ee3f05a4f]) (by decide+kernel)
def stopd7_82:=stops 40 [0xdf697d4265a2d843880b5d9c12bfd1919937ec59164deb26ed8a000629f2dbe7dc0814bea0e752db7ca182a5fe87bac7dbdd0dfd0df51bd4af843b063cb463e5d0137297df3ee217fa262a0fb964006ef4379a0f79642842c448e6f806ed45d5058264f87c04dba0a046d800b1e58fdf]
set_option maxHeartbeats 0 in
theorem stopl7_82:stopL7 stopd7_82:=stopg7 (stoph 328 1374 [0x47e2a9856225e94c10ae6c675118663e9a382ba901e8873ec0a5e9c78d995a6bb725c5712ec80da201e8a0a7852e0ae05da8e610ef5c0cd0f4a71fc71993436dea20dad843b16b0a71cd6cc15d0d38f5b5358aa610ef58ac24360221c2b998e20ecf06bc9e86c1981b1deb427803391f427ac2985603df1f8ae65d89e169cb8b,0x1e887751e96d415ec98551ef6d7e60df006f22b212f4d1f95f51615ecdb9ccdc7057a22c77aa79615e4aa68563215f83d19d6860f415e0d415dc83b2d0c20f4c21deb15d894cf7c764c8ca6087d30876082df28e610ef587a5358762a91f868e205722]) (by decide+kernel)
def stopd7_83:=stops 40 [0x139297c44d8fa66a85bd571c05a7ce3a165d8d6277c304c03437f9f0fbe7dc2be182a96d809c54071a7448c81069e88886a0896f16beb36a7ce18df00182b6d4044a2f9b9b1f5950db55f5000dccf87cc155b7cfb8af97fc84282343437e994480db3e0036cd0c164cdf00df6dd]
set_option maxHeartbeats 0 in
theorem stopl7_83:stopL7 stopd7_83:=stopg7 (stoph 233 1381 [0x1ac058522c215ac3c583388b4f7c5822518c58bd03f12698058121e999a45b8482dd75009827e82b5916088b024bd056a3ac5803ae382ba10582675108768d89b443bd70ab75a8e2a66d0afe456821f4cef8e0af8638907a7788762bf13203e3f1d8b9b43d1603c7621d80afa6a214731877df1c42a82be18e230877ae3851f4,0x408661ac54e38b2a8ec59033c0aa210eca71cccd22dc15b097c58625f307a21da1]) (by decide+kernel)
def stopd7_84:=stops 35 [0x13c293be93ba93b6888a97cf7531d8fceca5f3dd17363f3ae93aa93a697d66593a2c70350439cfb5d70340439cfb17c63deca24c665b18f0876bb39e6f806ba6485f1134cd61030f0ef68e88ec9cd55c29369e88e85268be8020dc11351f7232c701396df]
set_option maxHeartbeats 0 in
theorem stopl7_84:stopL7 stopd7_84:=stopg7 (stoph 280 1415 [0x73bcfd124605c9020b7cc14bd2de3998343d2de385a86ea241cc0ddb947d1001ab9b0f45803b7399b8e14c7e98154c09098340f7be8285cc1e8662880a479158d0b20ca07a6666d294e3f10310ec5acd4e5d0ec0064aa6b598a81847e64ef08f7e9e1778b154d61a8e5c4611a9e1778ba81cf7c031987a7b85a8ec675314cef0,0x11c268d1cc279df1c581247510ffcb1c44fe60464839885ac42108010cc716a98b]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0++stopd7_1)++(stopd7_2++(stopd7_3++stopd7_4)))++((stopd7_5++stopd7_6)++(stopd7_7++(stopd7_8++stopd7_9))))++(((stopd7_10++stopd7_11)++(stopd7_12++(stopd7_13++stopd7_14)))++((stopd7_15++(stopd7_16++stopd7_17))++(stopd7_18++(stopd7_19++stopd7_20)))))++((((stopd7_21++stopd7_22)++(stopd7_23++(stopd7_24++stopd7_25)))++((stopd7_26++stopd7_27)++(stopd7_28++(stopd7_29++stopd7_30))))++(((stopd7_31++stopd7_32)++(stopd7_33++(stopd7_34++stopd7_35)))++((stopd7_36++(stopd7_37++stopd7_38))++(stopd7_39++(stopd7_40++stopd7_41))))))++(((((stopd7_42++stopd7_43)++(stopd7_44++(stopd7_45++stopd7_46)))++((stopd7_47++stopd7_48)++(stopd7_49++(stopd7_50++stopd7_51))))++(((stopd7_52++stopd7_53)++(stopd7_54++(stopd7_55++stopd7_56)))++((stopd7_57++(stopd7_58++stopd7_59))++(stopd7_60++(stopd7_61++stopd7_62)))))++((((stopd7_63++stopd7_64)++(stopd7_65++(stopd7_66++stopd7_67)))++((stopd7_68++(stopd7_69++stopd7_70))++(stopd7_71++(stopd7_72++stopd7_73))))++(((stopd7_74++stopd7_75)++(stopd7_76++(stopd7_77++stopd7_78)))++((stopd7_79++(stopd7_80++stopd7_81))++(stopd7_82++(stopd7_83++stopd7_84)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA (LA stopl7_0 stopl7_1) (LA stopl7_2 (LA stopl7_3 stopl7_4))) (LA (LA stopl7_5 stopl7_6) (LA stopl7_7 (LA stopl7_8 stopl7_9)))) (LA (LA (LA stopl7_10 stopl7_11) (LA stopl7_12 (LA stopl7_13 stopl7_14))) (LA (LA stopl7_15 (LA stopl7_16 stopl7_17)) (LA stopl7_18 (LA stopl7_19 stopl7_20))))) (LA (LA (LA (LA stopl7_21 stopl7_22) (LA stopl7_23 (LA stopl7_24 stopl7_25))) (LA (LA stopl7_26 stopl7_27) (LA stopl7_28 (LA stopl7_29 stopl7_30)))) (LA (LA (LA stopl7_31 stopl7_32) (LA stopl7_33 (LA stopl7_34 stopl7_35))) (LA (LA stopl7_36 (LA stopl7_37 stopl7_38)) (LA stopl7_39 (LA stopl7_40 stopl7_41)))))) (LA (LA (LA (LA (LA stopl7_42 stopl7_43) (LA stopl7_44 (LA stopl7_45 stopl7_46))) (LA (LA stopl7_47 stopl7_48) (LA stopl7_49 (LA stopl7_50 stopl7_51)))) (LA (LA (LA stopl7_52 stopl7_53) (LA stopl7_54 (LA stopl7_55 stopl7_56))) (LA (LA stopl7_57 (LA stopl7_58 stopl7_59)) (LA stopl7_60 (LA stopl7_61 stopl7_62))))) (LA (LA (LA (LA stopl7_63 stopl7_64) (LA stopl7_65 (LA stopl7_66 stopl7_67))) (LA (LA stopl7_68 (LA stopl7_69 stopl7_70)) (LA stopl7_71 (LA stopl7_72 stopl7_73)))) (LA (LA (LA stopl7_74 stopl7_75) (LA stopl7_76 (LA stopl7_77 stopl7_78))) (LA (LA stopl7_79 (LA stopl7_80 stopl7_81)) (LA stopl7_82 (LA stopl7_83 stopl7_84)))))))
def stop_x_7:=toC256 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:3395=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 167 167 3395 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=3395) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0xaf88420242842a7f13337ee0ff39801af906fe11830137d1c96902a57fc42429dc855167d7f44b47ef1334947fbfe82dc9fc917b00d7493791ccc4f983b285aa5f4035f24dec8281046faf010e6407c814341d9414904ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 696 170 [0xa89c3d98b6e6b9b88f609d358141177b3180acd3a0b267ae7ba801d508e68f7ae3a1417b04b9956128e7b5516bd474c1e8b5cdc44b44d5474d530bf300335a23a0d510843a13315590087512e618420c134812f63a14363d884310aa7348a211af9e0d8c087d3598fd11aa14cce0ba39ebd1c42105f532ba8b0611ecc2668756,0x118178d2ef66a9c71080946182bb896b8615e2822f78677120c340ce0d585077d942d4553dd42d4af308a468e75f9810611866157d10efbcc67f3ea991be9e9c3e17f33c43be605cd7fd99e5a85efa85f82ecd2f7aa0b96dc2f4e18a62884332b682abf69e883d0bd59abcbf5afc70b53d9bab3470a2103344b13a184e60bfc6,0x64b9060a3f0818b080685043b5102e3850d1c10ea186817e8c309ea1b8aa7c8c28b0551542d305ee388f67a8d9a74c210206dfa419fa1b3105e3b731fa087514313862467f075e84623d66020ea407e19c8cf462c846b0c8465a31d37312c3e2051c362c0c8c66e50f984e8cff0c0b466a31578b021df2]) (by decide+kernel)
def stopd8_1:=stops 40 [0x2d2ff285153b924a228a4f2afe19ebd9ef824fb391f7c062444f3fbdf1611ffb230478bbd4468889192fe48bbce600c4d7d13d7f7df16149e34ffd98c18f17be2a8dfd617b24dccd2fd0411babc04399012d16284ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 810 212 [0x1bc046359860fba18a08bde09dc378e0871c77da265d5119f0a877a9af51da8b1698541b1828b630a1c0650761f066c562c8caee286ce651ff850e5318553d9cca0ba2dcd9cc42295fe0dbff2fd8d2e650f680de113f96a212399431b48553de0375312c7608484fcb9bfc22588c5374f0fa6258ec3650f4c77f2a2a0420a7ec,0x92e9c70a21d4c128d34878c73d0c08471c4205519bc22588784231808c71c4611ccde25cb50a534e8286aeb5f56a032c28ddf0c9c6ae56346d7c4531df7c28dd2f454d544131d36b0f8421084531d9ba980dea21dcfd16c3b50bf470b1cc6a9ecde044b02c71014d0d0168ca66a9ef5e1f4289a697a7510fa175f5614f6c18b0,0x13a8e86a9cf434525fb863dc2a08376530aa73b0f7b88421d810606182398614b4086ecc239e45a85550c350c4af9eeedd3f4461f4774c4331ef14969cc819ee99aa168da8af058e2154473a8530504a7d3dac877510aa20ac6d42aa7aa21d88aa7d3daa65417bd5f770bc1270aac3dba6259a83c239f0612e8420571b7eb1b2,0xc66fd640754cd85a85efa8ee2585c98541066186fee246574a2259df5164241f239c70a7bc9e94f5a03ab9845f8ecf660a2756b33fa179ee5dde39af9bba5e50663beea]) (by decide+kernel)
def stopd8_2:=stops 40 [0x1eec60c78c0cddc937320dfdfeaffd08c09304ddde021cc809692123c04152c2d7948383431f49eb49e949e7419f5fdff5bfee183014a3e7d9c8fbe012a222145424908a2033c3fce6005be08d37d1c28aff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 772 271 [0xcc3a1f49d14dcb0bd0274a051016a142b3a8b60d6a3c632866d04c0f8ec72d463e896066a583a60b73df1ee600cc3b1055b71ef504342049d87a61f44156d584212f716b15ba710ed473211ef07a239c7622de9c70a96899ba1e821c7316e6afe98fa0071c20ea250ce75203efc08c5333c48dc35c3d319f8a240bbd540e8f78,0xb75dfc29d4450df2296ddc43a6bcba4ee8283154c24eebe6e0535cbecdcddb86be521857f2feac4e97a21d14b8cd1afc70dc566bd4d510e8118d3a0de5ea2b82e61eac13412c3e9d0c7e9a398c33a88461df79830efbcdd19e5d7412c3e9d0a606e1e8904b569d0c14c9d674c837a8b017143c1d04eae398c505c664b0c5b70b,0x743ec1ba4862471a48c316a1508a8bd203c7878de172693d11ae9e8ea70fc7108c3a6e2cd187ca05a861a60d999bd1d0fa418f51999a1f474c274e7b42bd7c74afe0311b832919a8d20573986cbeebf50199cd2918afcea27175afab1d37516064e3311ae618316e8c21dcff9c766278c93f0a64b8e171b54c1eedf18764d04b,0x46354c8660874dd44140a8c5630dcf7de2258e81eac6047ab41d09850fd4f6153a747b0d7243da1b3a9ec8464a340ba0377714f6cc46e2]) (by decide+kernel)
def stopd8_3:=stops 40 [0xac1aedbe7b53f8adb032efac4181e65fdfda698262dbc2306026fa392025a2ad091fd637b08c1809bed62d74defee636bfad2aee99e7dbfe822d94fe015f10bf86aa064b0bb903fe5045dce0cfeff5c07f9cc00d7c437f0d56760528ff7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 709 322 [0x2e38510830fa3a274f6f94c510b5cdf013a8e87a21da88421006860a0bb323da1e8e87ea1b98570ff69811907fb59a971c460ff6b352f06e0f18ce236fd04d54976eb986003501e8613f0c9c6158c585adf7319ba992461d0d0571b08d730c16c34ee0d729c186e7b28238c450db5f1857afc711eea3b5101518667b3623998,0x5fe2fb77e9ecec96050a75f8bf077e98210ce1b8e9ae216be0aea1b1dcc31d0dc5511aea1e55fc41ad09e6ba063a1be02f72cf77d3881abf68bf5477d017f33c43be651cc01ff614430c0ccc272f45831ed147430230674119e24efa0aafd8eea94d095e7e553debd4cf1084f8f42fc019061019816210d3050f4b7c50c43b51,0xe5cbc61e0bdebe6eacbf2075106f938c5619f1c55315f4ea2c50f2eaf0bfcf0df5d272bc2d4d53c337c9c68bf850f057eccf2f428e152c877d2b2fcf282e9c561f874f5f0d87a2bd72893c70a280f03a78d7aeaf27cf2a0ea334a817572a0ace8a9c16287855e08dc33f542fd02eae546cf2a7af2ff0811b9ef141677c771ca6,0x17a2a8803ccf366bc08f62028e8fa2b30fa6af77f0aa235cdd5953a7c615a302d0d0128]) (by decide+kernel)
def stopd8_4:=stops 40 [0xc7049fc02be4053d08940cc82070ff39801af906fe11830137d1c9697f0a914f4de44a93e68b52bf8ccaf6ffa40e093f80acaf8858fe21056d6f68bf84e9df58820798fe26277bdfe731fbe02b3059d042d27c527bd3ff26083560510fef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 780 343 [0xf059494af29ecef5f4af260af02fe6bc31b82ee82ea437cc1ba67400b9905c482d841692902c86a17f9e1e86f8efc2c1d9c43b117ea9ac6bc1e8aa07d32bc763be53d6aa2c0b033882bc3c40acf65e0bf1af5917e8dd5c17d22b3d86e57f05f082f6416b20b414ad0ef88f63fe781bed51580b196703ca93c105fa32bd67b2f,0x3f830a6a60df3ba018422b308f66ba17818339faf80ff9f5154b7d5e26b09bd105f53dc733c9fb6f4a6081599f2e15eaa233e9a968d1c060899eaf0fa20f44ac2faf49dfc954f6af20f4c5508cf298578787e782fe524f1a0bf13bd02eae0bc906048cd640ba105c882da416a2530598880600b388175f9e0cf625a0c5ff782,0xa26fd77a0384d28f8cf1df35f1061e7fb0634889677d7a76bf03740c6119d0316418a295e41f2cfc85a41b9ef1fa5341d9ea7b4ef853d75308c640c4906208ea0453a8bde0f443bec2fc21d102cf6be881587b018638671d80c290cf16a5d9edf5705c10cf50584d0ce81873505e7d30af0618992fa2baacb1be6ba4ce0bcf56,0x8328459e8775300bc63181933529cb99e0ca105a5f4566e7b3237f5c19320bcf4ac3dd427aa533d88cf0415fea62788cf0fa891b5832244633c16b6b06349cc2bcd82d8190295a40c6137ccf40c790361ae031675306248e8840c4157846b80c718e1b018a25301922ac160644820640831e418e20befc2b37f79ece01caf05a,0x4210877c610fa2a889a114f5]) (by decide+kernel)
def stopd8_5:=stops 40 [0x3fe845fc62fa127091c8410a813e0e0a871685fabf872a7b00c88d7c355bfb06be19bfac6f641bfbff4d37ff8c7fe846fe30137d1c7fc2b497c2151c150e2d7f0e54f619b7ac6126f6fed34dbc2306054b7d21357d6ad7f0c704fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 1028 405 [0x18912c0dea60b1c10e39901bd4af52196eee21d0e0c37d95445c8ab22fc32c251c264194102cf2e108550bc77a99faa2106fcc69831436bbaa98316a57f1d35f544e6b2bf98c6b35d206256d4f282063a1b15ecaa22e45ef49cafeb3be9679be337af99adef2fe3bf50dc287a21df101474308108965171dfc1e8e9967bbf516,0x770c525a93e9d4211e45fd588ddb8530074f53d99257127fe8775e53ded69698cfcbbd857e27ca0fe54e5fcfe43f6054e0ee596a62a74e2d0da9ec28b0739a8d18b68ffebc745fdab4d1ff8fa20f42f055e0efab418a1f0428e60988f664ea25982d3a9ec2de5942f79ec00307f50dc330ef53dfb8fec6648fb7542fc0871c52,0x69d2d363b2eb2119afd477bedcafca77b7f2f60f20d8329eddd9e29ef5f37a626783d3830d9831dfede9af4d3074c9a9786bbb45b5a1e9abcbfc332751dfefea1d4a609f51df0f4d5e6b44edc1041f3b062bed4ef4ce668423175afab2718e96e6dbf0fd6085ade9a14b0feefee1dba41fa7bbe38bde9781bf03c0a225eb083e,0x1d87e53ded7e6a13bc73e53fbb0453decc534a3395397f3f4bcb5d85fc1661df6225ac7e983f12a8ee982360b6e841b18764d04bb75dfc298fa62588cfc76b23bf951554a61eea53761ee5d42a46d7218bab50eca25ac9c6aa732bcd9b8fbd236b1dfd7186cd5f513cd510ec3bddf0f529eef34b039ec162a709e1239d3f4c95,0xeb3f3918763a982b0cdddff14f9e5dbe7e9cc53bfa037c1a2d1ab8c11ce18764b2f4b7a78a8127971925b1a54f4d0bf37055a1a08efe6e43c0f9c8c627e9a349f4d633fb70f4497d6a59fc72985629a22862862d4f615ffee7619a5101f94c54ec7379cdec7fe5d9185e67d901ddaff1ed8068ec7fe241d3d4471a1387ecc3ff,0x2a058a8422a4561da4cc4632b1f3998c61daba34e]) (by decide+kernel)
def stopd8_6:=stops 40 [0x317d093b48d081da40a1038d438149f54fe01aff2606ab0337f58c24dec837f28d7dffa69bffc63ff4237f1809bebc0439902d2040d02850e34811c0a7f00aff25fe22be1aa9d97f60afbc40cbfa257c814234ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 962 438 [0x483ba6dcd60eb91bea3aeedc7d01dc2967e0b3be3b103e04efe0ee03de45a5a03dc43987784c9a33e259ec3ea6076c80eb1170730941ed20f61a8eddd9d339c260b5984f81e3383c841e120ed12fe7e03aa6a03d641ea20f49963aec03a5ad303c07bfa04245336081d42734fa1db7168683d0411540e9940e5928813c2751df,0x81a6c489e01f821f482992c3d1df303ee4e7403ec5067e0f7940fa9772c1181e823383ce41e220ef933fd60ec95a5a1e91e0b05c571626bb048394c77c76de81e6a84c101c1e620ef1cb03b0443310fa3b77e389fa98766c7b2587a53a9ce4b1d9307d09dff07c331085515f3fb70fd00f9907c883e25da104ea4b0e703d3079,0xfcf3a0693e9c7137eaf581b301009108581a3ff080083fe4764b59fd3a8b034669a0fe139a7c571739bff1606f795f87ff0581ab5e258ed1bc24f98d781fe3807f49977e0b03537e967407f089606e27f50cbf6fc581a807ec9b5ac3ff1d8cf7e3359ffd57979b07497af03f441707e4d4578bd3f8183ffeefab8e230386b203,0x840c4ceece9fff3bf5f0f361f46fd0cc427e6cef5ce213f37ff5decf1bbc592e687ddffffc04064410293debc2a0d4fd337ac40fe9ef37dfe1021043398bfe60fd91fc992c3c2032908607a04f1df32154c5fad64cc1b02003ce41a7746fb6a26fc36227ac373cb2dcde1bf37acc3b7a695b6ed525f7e1bf03c0202222586c07,0x2e38a1c71bf76b034e7a9820d29ffbb6737bbf7feec20c2338416420a2104933fd6b0342fe0b05ea3b525bb0f4c1f8c1a551dd3173d40820dba96aa270cbf4ed530f4cfc3037e91aa3ba782ffd8102116b080489606e3d8ec67bd19b01fe31c581a081fa2635e407f503cefa85e0729ad2c0e7782cb034207277cbd83c202201,0x146684347544f4b9c219210c142b6dc0928cd085c9313f083c820824eefe81b7f4c419f89fa4fa892b6d4b3f0a6042c5606e39ea208549821429bf44fe8084c87e109119c21121081083cf7edf8cd37ffbb27f083899185e67d901dd541bbbf09fea6c0b034765fad]) (by decide+kernel)
def stopd8_7:=stops 40 [0x8bf8c5f424e02342d683ce82f688aabfbfe89da0337f58dedffa69bffc63ff4237f18097ec01c8fc5ad079d05ecff7fd042769fc02bfc903553b23c40c8d17f64afd24b0849082fe515f347fbfeda08ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 905 436 [0xc8903689fa43330efbe982021c29f896b4769f299b96afb53e85dd40827f0fdfa10214f6a7d1b086ca7f904444f66ff084c94cb62783b4fc22124740424504184a93c263beacb6a044073fa8ee1816565a10f927821120820b3959695bf59f98561b8124fe396f4c0878843a4410e1086c89fa30420704144b855da63f4b7a78,0xe2b83bdfe5501e9a6f40f8e27c104544961e94c3d1045244fd2198aa2be7f1c0864a59fd44114113f077022722c0d022621c77c7686744b0f08949aa330860810a91708349422427ffa8edde9ea98fd31b3d887759ce1352fd8613e078ce10f90874842e4bfb042840f303b9625de14cc21df13c46b45fe4f4f65b87a21df088,0x8d1b473d62b8e60bf008d0996b1046641fc2322118908c0f336117908b0fb2f4afd02ff03f348c1bd611790581a7b1dd5470bf37ac581b83d107a178905f867abc83045c706307b413a811690fd4e668e7baa11cc4808b09eea85539c71df39ea67e113947bc1977e115976110919c220210f1086899feb0858ac0d0f48f0582,0x16d09049ec37c0480423d294710acb522f32e61bc048052097117e6785e3fe1d37e611e108fc81bf533f984666dc61781bf533d03f847c423d290a5f9eb0c3fd40fe008c88904bdc8cde68b3b56beac22e23a0478423b3cc23a22281a11c930822d26c3fb9846248c6a591ec23838a56d40fe411b9008d88046a4c046045815d,0x4e7a99f84aa56d1cca7f7612a119c25321291094499feb581a20bf82c171d0773f82c117927f1da37849f31af205f01281c96093c849c424d29fc246e7bc01261092c849445f29737f66ea20924849042472b986113f848c6a2d8e61229c6d2154f783da12399822c27b42c182443fffbc24323f847879846c4234212110b519,0x60d9ccc2ced02312129101c926092881ead618b61239d85ad080257212b19742ced408cb202303cc25120e410d61269a8b024b3b506c3d30b03]) (by decide+kernel)
def stopd8_8:=stops 40 [0xcfe2303dd8c18f1819889bfbfed630235bf926f6419f946feffd34dffe31ffa11bf8c6fa126dfc2bc737d18540e0a1612aa15290c75863e60438554f88881ee8c11e2064448d9162046a144347fc008fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 747 600 [0x36539eb0e61dac908154f7ef5824341b1f445398633caa7f417bce7298f68171fd831446e1a241a9ea7b05d065be0f06a88762126717d63c4def0f4582fc10b1aa7b42c650daa435730c89fca3e8537a3883087664f9b27f33c4b1a0611ad05c87511de848cfd84aa60c268e086a86473454186864e310b639a362c8211db2e,0x7063511a9444d47b2a579a07f051153a875a8a24eea3e7b5c7ce5934dc6a18da82e84fd62b10239985a1a69b0f4c150914f751216bc3b1ff95415e6f5c721a6f7d7fbfff3781a240803f3d5e48c6062da6f233cbae143e902b9cc2a0f5fab9b2bffe70334375f8a034bcf140e8d7a388768168da7a210877de27dbd30233ca9f,0xf833b1d45739d4c77d782dec829b84ec1938ddb69de57f8861a9f3d9a92b5576a6edaedb79affddfecbcc399ff9de9e54e4b81e43b42faf43a6f97390ca06f99e545e6a64623ed2f406f99e5358179946725c0f5af57860ff331413c78e296af3186034ea6a34d0531acdb4679a918d8ac3114b44fcd3a571aaeb4a07f05c5e,0xd64db47fe7136a7b126ed3620ef7feaa21396f781cf750bfbc47b28fa2ddf5e9f9d40edd34f653bca615ea6336082f31f4c142bff4f5e6a3e6963bf1941306ac4d55f940df77aaff7ff0a9fcca28c5ae1e064a3291a38ea29717259b0bebf8e80b977b2f32abc5cd360bfb415736f3578b5a6dff962c6a3d97981f29de454d1,0x630623]) (by decide+kernel)
def stopd8_9:=stops 40 [0x89f40057b5d3232044568e021e94faf3e013f8881ee8c11e2065fda27e891925246c8b12c2046a125fc827e510d2feffa117f18be8498e4686150285059d09550a950c750a650c7d05553f800438f9f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 1086 611 [0xb0874ffd1cd102b4c055642aa26302afc0aa4882a7207c05506381539a89f353e15310a94ae6180a90824f8372d58115f9802a32014b90a8885424c148141449c20a148502427f2609f084e84271221b5681351e782a0214f90a78a0a7481a4d3f5b5f9e9935546b02d36cbb4e6dbb5b56eb4fff7fac19f5e1331afcd82ff2f3,0xf5f816010afcbff3dbe2d57afc5233798ffc763e81cd5fc2ad0a80884418d1057c42bd23b1ff99f85526a418d2466e78d3e85d5ce6876da8385787057640ae8c702b92057042b73b3c165e87fb43d78b067e0ad888fd02b5215a14fa157a11b867e0acc80564519e15893056042af2b9a157a0ab481d60ab887a055a6a304d0a,0xd628e605aa501f0b50e02d3216910b4485a044167939884328c2c32acc6426d5503a5ef20f87c059c5059a402cc284016590b28e4426d416490b20a40ce3416110afcab51857a42b7215a110239ac1639a89426d41ba9842778e7cb20cfc2c629dbff04444d0b148ce16210b0c85844cff5bff105fc160b8e9edd842ad0b04a0,0xcf0b94817094d7b46cda1cc2bd7b31cebfc20c29743ead0b9085c6705c4505c242d0216f917fe49f02b22ae1c5fe7be617011093ff00b3cf30b7ca7c573d8bbff30ed3eadbaa38a589e1c2de216e90b7088611858a4af182c2b926101c467e0b6ca0b68805b26a2105b042d72218c682c4216012c4615f10ae0856a41109b402,0x8ce16c10b448592799aa9bc7b0fa07aff54e6bfc2f2218c3bc20bc49cd9c5d3ffc27873985e0445e9eea6a88769f5bdd4c177902e4216b90b20fbc82b846119e60bb8882ed3502e331c5906fd78b3c2ec205c472ded6815a1759102ea535506ae60ae40ad0ba8d447b4f4c05d24e617411ff85ce70afbdb387303e0702e6208,0x5404f63ff04fb38070aa8e39aff0c10820b648598476b256d5a7a2108761c3033503a7a603022233c30129f0e705c300205fe4398ec4b2154f70e05fc41059651b1f4417e9398602fc217d9cf0be8a7fe80be48739c2f4217c1105ee502f5e165117c61631d5a30bd895f85ea40e0b0ae896cafc6a82e17a102f33ec106b0b7,0xc4885fc42fc218890c40861e430e218690c3085de42ee205d842ea217490b988616430a216f133c2db216990b38858e5b76f3c14e97fede18490a80857642b639e15990ab8855642a82735fe152141821467a0c0ca0c0887385f640bc8bff0bc0818410c1c818313d865cf05c04305216f90b74882da216910b349cfaf05825,0x2425b0ee84db03b459ac69af525bb8026a220c7086324c837d7044d5474031c28c84018d9031a32c2fc3aa5cb0c64b3813026920b92cafe1782e3bec03183ac2fc3ab3e18b90c58862a431421899]) (by decide+kernel)
def stopd8_10:=stops 40 [0x28c34c13108df4755030d05057f1354f7398fdd00ce4c10c88c0d718c1174766306faff578df433750d165463462263267865263650c09d6fa1ba87fcac5faff9184993ee9f67300049b5f34542db2049a2ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 732 797 [0x627ac2dc3d09bfa22edd7adebd6853f4452bb6852fe051d0dca625ae232c51d428ba32b1d3750b1c560b542680a3b1c3782a321172d0f16cb0bd08481d2a2e5a8db34143eb27a2406c4cca1f309d16cd5ad9a0fba3e88427370a0ed442d733e1e8959cd8e63f44ace6aaf186c3d307a2567347d3544679412b05a3e94dbd0a18,0x1eceb437d767da5e22eb697a2caa2309cdcb75b1c571b1cd6b1505593cbb5a81716c5dad36466434381a8f355b69b15a0ce976b4b1cc22f44ea8e07c3d0b1cc14427c274514dc8b99a830864d106e1e1668cc26a369a7d35186a5cd4f555abab5326d1c968b5ddc62972b441e86f2fa226730c20bc0ade996335ae60a38aa341,0xbe9b836960baa96e7349f4c1bf41ced9696cb7306b5a343404a32d1cba2fa6a4e09218c59228f24b19ea335dbcd386b771b516b55a813ea203c09c6270ef189535656a76d5f1bad6c809466b9829a337a1beaca27ac9c328118ca3a229aca22bf984f75da6b28b08d73946b037243bea66c3d098147518358b142a0cb6f3411a,0x5e88751f63e698b6a237a988bc1a2b7c3b8fa20371f443a1e88cf35f471147410ee1b8ad09d5d186a98beda619d40fe3f445dedc80eae21d8845341f13ab5987d11817462301685f2eee1af9bba5e50d86889359d45826808c6563a68]) (by decide+kernel)
def stopd8_11:=stops 40 [0x1c982191181aececc60c78c0d1654634622632678652636604eb7d7fcac6faff924c1d56061b1c1c2304651b0a0b7d7fc867b7d7fc89a8263a70df6731fbe019518d18898c9bf900410ffd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 620 277 [0x3b837332668cfe8af6eee1a910d4498367300b4c84e840d4081a79051c826648e8f0fbc0d2c860cf6975b869c434d2211837cc0b48843c41e2210510724a578e7798cae62b4dcc7d2bfe606c2d12907b31ce6f583c257bb7e6b71f4fffdfce70d843a4a6bbcb7305b86c74c60b4084e640870db83c04132285cc5698e619cd2e,0x78c9ba94ea20f87a6d6e2b0f85f1cc1ae9035c2809e4ab847843c19f21af525bb835b26027832e11d90fdae338c0fe0f443b9fa61066343e1af835a2809dca36cd54743f901ac957406b045d985aa4d8274107c357204ec70474598e98dc41fd1c420663a60356220d548fa3313b80d508835337e315409d4e08e48fa3352c3,0xa8bf99b03e639c1e421e88b75afac1bf2f4e7087c96e174d364f585b9aa20d9485d3706c84c1b887436338a6b016b91084648362380dc715985535fa8acfd0d97a6b860d84a09ec8b9b6751d3700c8887e388c0bb31d378e063e43e1b011d413d11736cc74dc325260fe0f40d7c86bc4c3a6e019210f97a2b71f40fe1f4416b1,0x152986e17d44de8af06da6a3b86d847441b59306d44171dc16b21b0da4826c435c23a1b418e6a816c9079888d74ee80dabd1e84e398101f8e239e8e06ce436620b9c1e5206cdc295a1f101f4198d3f40cc0e1f43619b1c328c4835f986b250e87ce75605b0518319]) (by decide+kernel)
def stopd8_12:=stops 40 [0x10db43558d1beac6126f212269820a9f46658406de431dbece63f7c037fe4c10dbda37f20c2869be848a162a16fa16ea1a3afe4069ee731fba03e305b50d1beac57c24de56ed7d7f71595fc3a5777095ecd17d9cc7ee800410ffd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 696 458 [0x19c315ff21df911dc8f3c776795f4ea2c21dfc1bebd4cf055325e9a697249a1c8d04135b9a121214bb7575e9ab7345b9b836d2954c1b990dc8860d8486c040b6c84f857a686e2437022bb18126d395a216c1ae90d6c9cd06b44d86ae4590c1b4af686ac4354396e6a0770f40dbc86dc42da2044041e72105929ce6c33a1fcedc,0xb3f79fa3b92cbc1dfa98cf1d10af03b86f92c4f98787873cf32c1bc1d837b21bd18e06ee4106ec504fe798655099af08981bc903cd660de0813f1c11f1263a216be46beb6f41fc37722027d2047a43f1bbb8376222bedc37526ee86ea506b83a67c670c0bb00d59eef861f45683742c0343470dd06984601afe8ad063a474302,0xe10a0e0c82ecc620df09847791d19fb07044bc037e220df4f302dd2110907a08418514169e08423bf544654d1832ba88e783813530e884f0e0086fe47d3619c1fc2dc2179bf1cf620df485e2105006d4754233c306fc410837d21541019a84c43be24fc1be105842c6c204fcf40bb71e4f40f23a33f09095477c41e94f18583,0x911fea6ba03f986b843883af817fa99e654d01c8916ba07f0e40c730601ff5c0bc38f21c71a81419412010f51198dc961c692fc1c610e2c95ecd4c67234cf91f6d19b8714507ea9848aacf417c730712438824b02822823f24d547aeb3b84fa9af84f35c370c3bf5109f1e85fb3d03f078702438721c31420e14f300b7885024,0x1c99cf16c24677c038e3af838b35e3be1c]) (by decide+kernel)
def stopd8_13:=stops 40 [0xe9b5ee60c9826f278bdce6006bef1819bbd46226785f6496373bc84cebf85ca3f7ba4446306226326526366feffb58dfdff648833f8064463051444d7c2650b20bfa091afe35e5ee731fba017e82e468fed]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 827 507 [0x13d1be5e7b25d40b7c8b9e1d8b9356a66cc4b1df787364c1cd12621542f16127ccefabc2d84242e4ea07d20749601cc936073050050c577d3c27f2c318999e1fb0726712e89a0e5c872c438f20838c2050a501ca967d821da04caf038a39e083f986ba438932e06fd4cf077c0394260a1084084af283fa02783133545ae6797e,0x669ced0c0998ae050e71bba97d687c3a3207444529a23da98d02e12613d5874240df88073a410839b35230e60d40b808b9a1d874052166cdfe841ba9901d9d20dac77c10ed34f00e7c87a21dc80f90200f94f5adfe80f0d61ce13de0779a9f166c961cf10df5a7e9e1ce9039c285cc222210294ef350a99b0969e0b9340df4f3,0xbfeccf0ea8d40ea4f7d42fc1727b0ac343a73ef54170e88db85e1af10c80860b9498223220ea0995b420cd57ed3d320f61d398e17ab35797eb5f04a3f53d9bab59779bf513e9e8acdf0e98874a52ef302bd40f529877aa81d7ffe627c717b3071d5c9a82e422b03a4223de040fe1719c33c9051050b33ad00f860fd4f617110e,0xa0ae73ef2f44658d51b16e0dea4b03af26caf8e22fe586f533c35ea3b5e17f80eb88223e3f97a7639ae8c23987a2afc307a2a88c213f413358074e4fd35f0eb496f510e99a303703ac27b662370743ab207466a2a9eea208da95e3a2531a8e75f98106118415a20671c43bef319fcfaa646fa786be432121f0bf99e21df302e6,0x3b622b0d0661d81f65b876a701bfb0ed0b30f60766445798c1d9115edc3b121d813776a2419e1d51041928ad3983330813415ce75f860f40eb0e0eac88c67875245aa0ba8cdd7ccc173110579840d]) (by decide+kernel)
def stopd8_14:=stops 40 [0x6c21b79a4a7f15b6066c08fb7b4e1684129fe731fb601821817adedc3032dbc806bed1813ab1bd85ea0dea7f9cc00b7ec3c6ee5c2846e84e2bf924f600235af8d8afe1666f82277468e3d3fce63f6c030437b78c0cdcef1fb24082e4feb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 652 945 [0x73119d36dcc1e09c180ef88778705ce5bce1e210f0cf7a7666aed90d1ad4c6fe3ab1924d0b6e5c254dcd5a20af9753d37594d0570bcfbc7d03c2233118c73d61e09a8ee077650e80780413c61df90dea0ff83be257b3a9b4340dc0ef4e03bc21dd966abcbf0ee8877260e69bbbae1dc1e715428666083fef5b876e5542fb31be,0xdea17d4caea2c7e88b72f4d1c550ce6d7e1e88ce9a5e9a38907cbd32fa2c7e9aa6a9ec4229a1d35acbe8b674d3db3740f248790446b4d8e2033da1e81e393794b0f20ea82e60341b1c407c47337b0790411896e88d16a5ad15e6f785ea582c5e8adbd0bc3c7261078c41982d2f06c1097357b41e883c523305825e2bf676736a,0x78c926894375a686c66180f4c87a459cce9b8187986dce61e590d8bd0da2587a272e6183d0293a2a8c0f3cd447b0f38d4370f34d4c334a5a6d69a80f28860f30a12a6a36cf007d3a1e594256d46cc1e5113377181d4331a1b42c6a75b5135730d511ae185ec97d69b9730c20bea1bd4c08c90548d0cd6a58dc635a6ea899e5a0,0x7b0403d7263dd41fd2a885811ec0dd4723e68e8fa2b5848422fe06e1eb1047b1f43708f69542b583d03d531c9793d03d423e92f5437090687a24094ced1d0c1ad35985ba3982b9ad365cbc1e81aa11cdb44a63831d]) (by decide+kernel)
def stopd8_15:=stops 40 [0x1222e04bdb80823d04741e1feffa08ad527e434e1e87c683fa80cd181d687c2831a9fc0226bfa1064504b516c53f8064463064cbe1bc36f14757dfdc3fd7f23104bbb4e1a9fe7300526bfa909e5082d3f806cd7c26cbfb605c8fef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 822 749 [0x7d0efaa880d90865644acb474fd34730674cb3ddfa8b2154cfa895a971c41e98cfa75160f4a662a93ccf8e1440b107b44e61b31546f99e1ed10dc4200e90d40d8886544553d8ce6798afe0bafa8b1fa6154f681053d6080fa12599aadd8e63217bc6787b240f6097a602d782160f64e04833e382e05af4b3d0b471211beaccf0,0x20ad337e2788e7ffd54408337ffd4567e88f868eac83b51ba30fab429950b7ff87a2ef51c57e341ee9a0d2ce67e85043b19cd95734dffae388c1b1df44b0f03e02b0aa3a20f446b8fab4307be4dffac3de208f6019718e6be644d4d0f0f6c8ac03ad2b06ca432d26119e0b4bd1c0f6caa81fc6460f7487b8567bbe1803db2aa0,0x33d6406c5cdf77ea3a602ff533c421086647467ec20c659e1ef516dee9067abafc25af846c55eefd4587d32ba8b544833c3e435111ad1d06661f7682b9cebf03e327783fe302c1979c50f889ed6bac08c1410ec42585f587313d6c6584b3d0b37a18ad0fa7514a34c08c1410ec46c1f0939b38beb2886f787c249601cf18e16a,0x8340f23e21ad69edd2f0fe0983f721fb10fd4d40fd0bb8841f1103ba21d7133a1f990fc8ab943f1207e043dd87de42fd7c961f71743ed21f610fac87d443b9287f4e8618d5cb269dcd0f4dda2d7f20fa498a30ef0bd12c3e82e983e72083e63de19dd602f76a07ca4571d982fe81683dba5f50dd15534bd1063a474307a2a81f,0xff4e0ff087f66a246c17c1c3184c34b26e0bd5496e860fe8d40fe4f7d477aa0c0e85ee446]) (by decide+kernel)
def stopd8_16:=stops 40 [0xf18058b1fbddfe61836f78c1fd0a34fe2c6c011f7d5d10d125afe7ca8e32bdb8b825f67f434e2a9fe73003c6be32a8e2689a685c6bfbfeb7fc2ad8e2209e1f7d9fb0d1c9a7f9cc7ef800cdfdefc52fefbf313ff25061008fef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 971 314 [0x84c1c2f521491a9ec160bb9052c97080a6a08087bea3b85b3440322a9a389d305f242952ae12f1101e3bef6f0694a0582ec56be0a512ba5e5e9aa16ada81f4d01d5c42a8843b4ee2662756b580ff0a0dc03322083c3f521f59154cfd7c20114efcc0f100487f64040020b877641fc35c2198910ee1fa10fa887fe43fe20a492e,0xf989de0b05e4829a4b9020391211deee867104ceddecc3c333217d9089c83de420d381cc21fb13bd5beb610488822441020833d0840f21ef10f588207113b50226210390f07b8837c440d2206157102c881463c1a628160bc15af82984ae97881240f1020880e49608087bea679ae83e3353da10188e82e17d10a58a097c848,0xa3638ccc2bd50dd07a3638a389d0d1c3741e8d3f40c74868e3bd4b67bd503af289620d97710ee03bd26cc89620d1c83d161d1df19e20490ca587f4403d066a417c1fc10fb487ce557f998804192aeef87e7881041060a04043de201139c67105c882c43fd220fe4a42e1de12bc35d2730cd0805f842972082a7082843f721f61,0xc12af77f5ea3a258cf10efebe041967dbe3a8409633d9ea8cc0ce497a210749cc30fa077c40ce0a02fe21ba88420220420e1398604203533cf64b1f458bd1083e474327a2d510610efbea20ba68841e23a0ee083a441c3ce81205c3c4803f51dc2f0dd08e87ab417417e90a608130108a083e04d98294a303e25525abc631907,0x87236a0852754770671c4803e18010a688b84c24391a9dcef294a3a8a9e35cdc7502c1f102976f5d410a0884e7738ee39de6e3a1f0420e94a02ff3b58232fa07e9d41098884a4dd1c6d750ee39deb08484042326259ee982111108424c60f7c8876987a232c8421d0414c9400df92988deb33d9a1060c2f6874d7cf2bd9d45b3,0x11098a39cc3befa94c4178d3710d4a04342810cc88645080644ccc5e343e021e01f01703a625e340e7ce0bc366219d105618090a6c8b84c442f1a601f22ec1c12086244303842f3df6ca418e946ac3e085c4e6216910b08ed44176d0f42f1205d3e0f8907008856442a353d83b9bab583d119f1c40213910949843b408114c35,0xd51632d8367219d905d67bbe530f99ebe8214]) (by decide+kernel)
def stopd8_17:=stops 40 [0x36682e27dbfe8212f44c30d04ba7f0111af871a114afeffa566940a869689b2bf89ca26b825ee80c348ae9fc47667ee3e87cebfbcecfe895a7f71dec08fbed00869c6d3f800f76be56289aabf957a153af73fe9fc03035d835f113408304ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 699 1078 [0xf7b43d1610ecc733de14b415d9843b912cb84230ed4361a38813a69df5100673010c830f4c144733f458fd1629ed9ba15033cd5decea2c7e899d459dc10c5533d43c0c288260b908f5f3309bb439c76b0b3386d42b1978fbd643a4c4829a0dc16b58a1e922b6766d44731f4a60839d19e50c7b25a28ee30ec373366823d97bd6,0x533c42a94c43b91d19f83d1540fc82bd20a66bcbe88c21df7c729ac7e8b67702c5a18f11b0c3457fdba7c8d30b017ba8f91b2c2fa8b0ea8fc0b1d8e2b10e8164dd5324ea15d45843b535d19dea1be7f4c0ea25957d03d3d4f61be0d1c27503e7ded859b25b4d88bf5a6a0d0f446be1d424242961fc5e88770230cc466f40fe11,0xf3596d3026e1fcdf77c3d1dd7c0bfd4cf10856236cc6887723a33f0849dccf10ef983de2d477f3ddc0baf8be8d1ec185530fe93f18adcfd7c07f2d42fd02ee91a3c2ed1ad9e05934c569b6d415a17faf49df55300683fe0a1e89fb410ed02d1bc3be679fa210877deaa610efbc560b7b2597a17d437105697a228e860f4c3327,0xa98371a83375fcf1dfa95fc0f85ffde78203e9478ea20375a83b5296678633ddd17a2f11d7fc4434c]) (by decide+kernel)
def stopd8_18:=stops 40 [0x28247f0b947415eb7d0387f0e367460abb23303bd8106cf4d7dfb6a9afbf6d432430205858131e020a163c044a6c7434a094d8004fb5fe89197f7801531d2800bec1040a1298686953f8010c7dfdc2fd7f08b04f7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 1064 381 [0xe66132692c3a03539d4c264d25823087600e1910b588a44dfe902289100882281113c81ec1c1e81407827081138872643813836d21a210c22691130e112c80c292888e73c44522e8dbc6154dafd53232cf421df1004aa81f044a222490c1e820094180db086844bd10efaa81f422411d0c210b01eb90457f49df773c0610955e,0x5426f2111081bcd10e886104cac1ca10e0886f24670dbc869c43463af9c308274b476603f51df66f353d133860e517a3b44bd539f79ecd96ce85d540f934c9b2c3a121795fc36e21a690d14eb0f66822999603ea5d8388562f364b3d8fa230183145e8ef58fa2101829a8115931ce839d45b1b59ec97530aa4782f16c7507a34,0x3099343ada23010966a984c9a1ecd117c823014f1043b01164885ac4983444b2611789ce81174a0cfc414208b85d88b6411838323386e0434f21a3933fd60ec94c1a4782c1715c4a5aeea08b45236b0a74898350ec459208c0d790af3622c1ef77ccf04af08ae445627b007dc95e8581021003ec4d85c39930422a91d0f9ec04,0x75b477deffd276889a4e7a99f882a411b8e0cbbf11b4bb0e108ce1b890d4086904cff5842c527691e0b05c573988465aec10898446c2072a45ac2a02249da846623b19c1802601fe293b4046b26f1cc3d9baf54c37d48f11a88234911a0a0f4682339a814f9a8233111bd66ffa99e232967119088c679c46222309d63bef966,0x39621c310de88ce1b910d44869275818710a849ecd11e488f040467208b85d88b4440c09361e823b911d4c71080c34d411d8808b6442d6023a94a582474b51aa06184118c610877ac047431c42030b35046d2239c3d108c444732260d108cb75d4113888e444712070a4039d2842381116088de6a061445cd0ec46022061c9b3,0x241f0967170f66eb120cf79bcd045022411120488120088fe43082e560e5c870e437b23386e6435221a51d6062042a2274b4046c222f94eebcda0f6688ee59c47e3ce1e2111f4d4c23e1d63ba9cc47b3de023b98e2101879a823711155ce2309d6213069cc9608ee4e9687b3444f207a6447a3cf505c4163932687311d088e24,0x4a424c111c8ac831621519125c892c44952022f12bd0b544018a93be3821e901250892643d347048021e818a1a822e9a883d321e21124889224e624810123c9ba82471123487a06266a09184048b26cc2289e704392233c48a22449047f221220890e4260b890c75f33018910e71dad6f9ea3a824291210f7ac08c0622410ec4,0x7a60f4c5e8ac7d198874048221e818b9043b40b46d0efc7049a224c98e210877df9e6ff1148a0120]) (by decide+kernel)
def stopd8_19:=stops 40 [0x6e7c9fc0393abf4427fa1f09c800b555fa1d14363f96abc4ee015f209b68bc23fb9290072357dc943f8010a7c2bc2fd77a19142e3f858a180af5be8545098a111fc024446064aafb918fe015f10646b7aef8ff39002bfd9181115bc5de83c5068fe01c855fa0b7f]
set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 245 1179 [0xa8cc267b35410cb532258075304b2d47512cc3e88e660f4c3e94cc5e9a388bff5003a8815ff0d50a905ff118c2399844b11cc46308e66042191f1cc1e98fd307a61f4c21006230cb75158fa538e61f4c6258847313cc4b3050a64b2de388e601808673a98a5e98a0a398bd32fa60f4d1c2853a997d307a68e1303e63f4d1c566]) (by decide+kernel)
def stopd8_20:=stops 40 [0x61afeff619e9fc0507c7cba1850d28947f209f94434811200ff14320f8f8fc554227f00911180daabe8c60417f286f8da844fe015f2043ae110e847f00af885bc8193a2308fe007655f5e3020bf8989de3b3413e8057c42fe1852577a230207fba1497c10ff7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 505 1186 [0x224ec19d4c08033988dfe2c210ce60be13f27f0e6a88c80170c7116e530a602ace93f806210c4233ca1e88cf0f410ea2059e18a22d4cfa9cc030f416b050dc17119e205acbe8ac168e2b0f4560190620589030053260b508310e88171c2862d9428835f2960810ed43730ae00a643d04342a88014c98288acdd34710aa1bd474,0xb04cea23dc712775c7108669bcc2850f42c70a1aa6113f990297048031f4e66258ec7d154c7389e21deb107a2a85e6a85041e802810483f534730015453e85b544084b59aa23200503512b6605515444b2a81da27aa2258ec281325aa68a3b1f444b2a81da7a6a88c630843b0ece335536a821f7fc6281e60772c3d0a83d005c,0x2c0b9dd8cca61ac2833cef]) (by decide+kernel)
def stopd8_21:=stops 40 [0x28a43f800cd7defc52ff312f8610dbd73e5ed7a41f15aa51387f00b189cc00d6c437b78c0cdcc2e58e8936b0b94749bd63091067b00c88c6051af84ca165fc3953d806be20d36f0915fc6657b15940e95dd33d3dce6006be41850237d1d57cff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 461 1198 [0xbe2210874108a624ec2dc12f4afa20a23544804e29f1c5511ce25e1c627f8e21d880228eb12ecd334713e589746a205a1009704119e612e8c704b928cf8e612e087a2059e18d73de10801288fa3b529823200502555445b98bd2c3400a06a096e412014c9a3825910c0d002810f448053260f428cc43a80170c72dc7d10ce398,0xae1e3a5e26318e204204c023e961861314c704b322b93f62621012d0934810ed446782a8acd51598118c00bc4e62265b82619130492e7315f007e20986404c0293a02611107a65503fae098244c02cea3a5e8d700f9aa237d73d882fe23d8aa2b099edbd32fa632258204bd31c47389765084bf21e9ac7637c712767e94c4f04,0x3d3009904131c8098c43d04c52026098e098863941861328930c1e883c4c922b8e97a13208098e47d04b62203c12d0c73098e6a61f412d48]) (by decide+kernel)
def stopd8_22:=stops 40 [0xd0ff23909d4de00ffd1391f7c00e7a51b8a350a88d1112323fc73c923baa6286b659f3118d28cd0e8c80394a5f7ca97b3a30fe00431f0bf408b5dc6ccfb7c25e8bce3f89cbe5ee8c41f095a5178fe55ebd858a183bdf051a5168fe7caf97ba2b00ab7cff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 407 797 [0x5a526d1338d44256923c4cd2099844cb28ae1a08f68c6316cb4a4da25f901318898644ba351095644253925ccf0bfa33d7d1d591ec46a88cf047b31ccc23d809725607457cf71c5621da88b35a28e255101f3473099933d817f467884be3515a12c488994c36a09604c8b05a2a8954407ca71ca661f4d73dd474c5e8cc288578,0x10202f354d7d1c473c7e96e18b710ecc22b7689a47610ec551982d511aa07f07a239c761ee01f8e210203e60f4553d8b471020b754f5443b107ba552dc4d22cd7bc803eeea88a21a8c2109a24c73133c94ab50268904097a411ce2681421338c710ec4526dd6225d442679399540eea228a698b6]) (by decide+kernel)
def stopd8_23:=stops 40 [0x83844fbc90427647881a29511a2784a48d9027516212d88e6c1974682d528fd28f5119d28ed119528e50395212be115d00911035d182bed17f448cb62be32e02d47fd8113e8023957d7bc7f23910ef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 693 1235 [0x76f4763a9e08769975449ce70a7510adc0aedd671d92cd1c427c47b30ef58b9b3d4669106ec1250d3fc53bf13c45b94e5bb4fd9ea3347e92ca788303c1777eea286a59dfcb513d4e74cc7b127ec0aa27a112e654d9c0238e160c837ca65b8ae7b13b30f988a73a7a68a00b86df2e60188043154178b51dea23d86282c76a23de,0x96ec947ce398f64b4fd8266ff7d4765e89f4d7349d59337fffcb3d8153e03b7d5114c14ddc8463b8e70a0e1db9457373d88400d243ee863f44e14c3c376ed4288a008869fb4f4fd4669153bb10c1f7fc228020913c45b94fdcb4e2408a24f4c541db95dc0813cdaa85719e3d92f339b50c3991e0b39c570069227701f319ea27,0x9ce5ce64b0bf8ac0f8af8e69f363b13fda68f9d4451dd2d356803494f28eea8b03286f9ee986fa7a92e83a753d8ef8675ac34515cdc56e50fbb5314574e6e0e1db817dba9185856e723b0f9d34e9f5243124652339d33d92d3f165d093a2e2a078df285574eec947cc4f408c9fa66cbcea1be41a062bc06011c44f2996e2b9ec,0xb96c6ee3005038bd29e28ec067b25918c4f29cf07a5b947754400946a5b947702b2dca3ba5d6962dcd3eb9d5c38963e67b0bf8ac0f8ae3b13e5]) (by decide+kernel)
def stopd8_24:=stops 40 [0x2935fd4bf903a7d00d9af84da7f6c21b796ca7d00b1af85eafee13e8024d7ef2fe1728e96fdc5f6731fba01bef26086dad2832904d23ece63f74032a31a3113190460a0d04fa213f888c17f689fa24649491b22c42420eff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 536 1298 [0x40c730586378d02014087a608b1d4400b8454c2dc3d1468c100b86a5334735f0e89433d87a34fa9cf061d881de38aa2b0c18a61d8829c70a61024216a9b47243173d1c43b10aa2c8a242f913f87124ff07a6327c4230ec38bbfd4391c70b1c5515860a143d0d46233ea61f4371c70a1e8a7b63850d50b50b50c462006631c298,0x60aeb70fa7061e8e38af343d31639c198f462664b0f800750430f420c14c61e9463400fc4120198982d4e0c3d18fa2006621a3883f1a7a2da3de288420e0c47e3b740b47b5614420e0cfc76e7b374e9809882a7e0f00c467868e27c73542618a2788cf0c5e9aa60050350b6f8b713a8ca00a04316e112308f1d4c368e38801,0x11c5518205d400e388cf0c50f4d0c3b182059e0816183d158006219fa2a8c467d4c52f4d0c3b188cf0f4c55515c73430ec6233ea6a9ec30fa298c12017887a]) (by decide+kernel)
def stopd8_25:=stops 40 [0xe9401c6ce8c8cc08367a62a628648a0a0016a8e006f9d387f00218f85f9ef404bd7da490fe02235f2b32a0256bed2387f00c1af858a183be8051afa8d23f855d05f69147fa056abed218075afe2769f40226bfa13f8064463064c14757c3fd770c7a0fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 590 1290 [0xb08c0170d300f82959a9874c29410f700f87a169bdedc14c0fd4400946a2bd1c2d333c30aa21586046043b042040b9df894ffeea211cc11843b11b0a544e6ce2facdffde2951108108051a22f8c3194fe1e9df9896733f44631b1df7d4c3e98d8efbd12c3c14a4c7298a388d7100a50477de3e89b3425e0f42c725e1f42c725e,0x9cdb58f986f82ce715c015489d8a3a79e14b8a052e97311cd08e629810069202929147c8128c52f20a5c503d8ccfd51054f45b467e8e153ccf0c3bd447b0d51181204f8e21d86a8ba30261aa16dc0140868e23540fe0a60a5a6a0a586a21d8fa0a56416a885d1a7a2da33f0a5a44214a488051c265f1dbd40214ab052c26146c,0x714808a3c79d3053c32d3ea2307a213c10ec320069229811f414ecc7053321e987d053225e829d18e0a72708a60a706a0a6e6a21d8fa0a6c41604610ec4242951db5934defa8aa0a624c600952b73829a900110880154f787a0a684420235a6a33180220eb10a684967e88c6363befa985cc52f350533202991052e0a624d479,0x48c2c2b]) (by decide+kernel)
def stopd8_26:=stops 40 [0x10c7c6cd3f8088d7f32605fc51d5f0c74fa02935fd49fc028a226be593f80181267d757e4fb4b2295c52a8fee5a4015f205b68bee7f2a937d298fe013455f5f514a202ac7f004d2afaf98fe20ef269688be23f934f84df390026eabf49e29347f00e56afd2587f0012610fdd]
set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 340 1341 [0x7f2187d003c5b2a51c2693ab07a5330251f8163a61f4d1c552dd4c0ee5300c147e043161ff8e20c41ac0351a6182a2d8530a2e384ea169911b43d29c7100673a982d4c3e9a394e236c71002515618167300c43b10e38418b14163a6b88f62c505d4b751647ba8b14c1e9ec3cc2dd10845b0baa63f4c1e987d29987d354c08e78,0xbd308a47b8600699c3e8a399bd13b8a3987d1201408fa68e2402e11f4a71cc12188771fa0065351cd1c2a7a1b97a6040adcfd123fe1aa2320ffdb84cbd30233f3f4480]) (by decide+kernel)
def stopd8_27:=stops 40 [0x9447f705f400c6be27abfe437c906ea7bbcbf85ca3a18b792787f88c60df5e30337544c64ca4c6cc58c24419f4032231835d78c0cdd6a31a2fd2889ae84ca3c285981ca41d730c2908f8fa1c6c2c126ca5f4a5d4a5b2008d6df]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 634 1352 [0x109f9b428752c3421070609e700dcfca8a7b9313ea96d6f8dcfd3f0a530a85cc454f0a2023c953ae603f941408f3cf8e66c106fd304175ae15b9f88023cd44241e9cc4f03616981445118efe9ede88c153d1dff3f0400e257d305c27e2781b4f443b8a398fd116e7e8900ec4347116ea68e2007b35300864ba06a3f051600d44,0x2fe1e9d23500824550d9448a6b050f42993d0a050c05a8502c7307a27a0c8df0ab4719e20cc35ccff94194f75965818b989e082b1eb5c1b73fc4cdfd6787c2350dead3cc50ff8a394fc3b75c2373f28903f0f846d38e60a27804f144d5c4340c3c3a7c2353d7d103064ce682e7e278fa1411443e984fe51bac127a04fee83fe8,0x1830a0ea4b4d30006041d470c2c38e60a611062b986e1b376a240e0316b8e850a16a38ed02518fa3862c8b650c5338cd3d96f2b3714452d9458a0bb86d3d87f43a729b559417d0e506ca6d3159bb6ea630c3d1a37f1ba89df2bc051003f90f43d19aa1f8f196e00294801a7986a1a08f1a6e02d44119965750bdf982d428615a,0xa605cc5666630975b2f35db65314c5302ece58938563b7740030f4729a0875]) (by decide+kernel)
def stopd8_28:=stops 40 [0x29857b9c8fbe013920848881ae9d9182fefeef17f0cbb868afeff7517f688ff6897f648ff7e17fa48ff6d97f09d3cbdb8783850eac38787c5054c0ea50864f23f8018d7c4f57fc8afbfd9e5881817aff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 1009 1384 [0x44ec4231efefbf8858f285510bda1638802794f1634d4752ba82c6135f54aff7162c8fa2c5fc561e9b5ebcbf4aa7b5602c510f41624d4909b50584202c110c02c518e0b0e6a0b066382c090c0b144e730b0c4576602c010fba0b124c85883bd9858522bb3015fc87dda9540840cc15f889dc02c39058621e82c1901614d4298,0x5fd58278b2e451c43bef0b2c70b2a53f515f107a23986f6239c77b2038bafc12e7816509df5102c990248a05882ae1ed0748c973aac63bebc12e78c9f0e757c398ec417f058857f6b9809e5d87e1b009e5d93324fc5922613c423ddd8027913f0c0b227bfa9ec3683f3802791da5a385f9bc27e27885af080fd1ce02795810b2,0x858f65f9b49f9542d593bf16a89ed193c47bab74fc32041e9aa7b306b170982b7d78c2d4932c2d4139c04f22d3916988b4a7df0b484010489f89e22dcf70f6bbf82168c802794f1688883716848ee05a023e8859f2009e70b1a441b8b1847702cf1553216748affb9ec7558b38457c59b3ee2cd11664eaf2fcbfab0598284204,0x5b622da940136767404a285b322b8b6050b5875d3c5a523a2168082cc9562cc10bfd7ab97fa3c58f20b165597f7410025110810af1cd2262016d0a16ccea82c8955eb2b9cfd8b646a278b547646575fabe215c0f9cc11eea2104d73c6105f8738b6245b02aff316bc89e17f1581f15c3dae6027916b8aa8805ad22d61f7164c8,0x785c23530b6a45c123a8c02cd111ec5c02649e840b11ec5bf23fe8e249e2d412683c78877df3e89eaea216f88ea7a7bea954203e23d97a68e0b7a45bc3505a7354203e63df38877df1cf70f82dd916e888402da115f16c48b5a44fc2d3110ac2ff5e1bc03fe0128a750842b0f4c274aa101f2f44210ac3d302dc9c0b7045b738,0x15309e2cb91d3de16ec8b7251cc47bd518b7d8f70db9809e700279c2e115aa0b7445b828e62e3917188b8a45c422059e2859c295f42c4915f36ad059622ca1e62efe7762a82ebd5f15d73c813e386c5b722d71004f22d4916a880b864f7cfee6c1654f310aa2a8aa21dac2c3582db10f4f78f45]) (by decide+kernel)
def stopd8_29:=stops 40 [0x184129de723ed804e482122206ba764608f103451cbd2995298d7b00afb44a4813a1babdb978ff391f6c0272410911035d3b2305edfcde2f619730d140e143ab41f1415343a945ff42193cfb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 532 1480 [0x21611218124716635739fb2804912832e0af5695f55fab87cbcf9a0bf0da757ea73289e17f1581f15fdf3013cd42f7d45519a7f70bdf802793d97e6d27e17fff7e5eff624f3dedd3f2a058a815b809e4a9fdc314010489f89e22dcf7f7dfc45420f68a009e53d5c620dd6463b8aaa64515ff73dab28afa7f72abaf2fd17f3dab,0xbe128f98763013ca38d146053da4ff736b9f067ba7a2bc5a8b8328e89eb233d97141706aff79f8d7d13d5d4451d0f4f7d51987a07f16a64eac317ef391c73dc3e51384867064a34f351880128824ed45794713a33a81f2f45782a13e2abe5009b380128a50d5e83e0d3cb468c461f8d597f74400944662bc9f98500248a757ca,0x16d8cf627db8dc20e72f4bc01e04642c95bade7a588e71cc5c228ee15345e85eb54d1c4e6e6a9aa611cea62982c082d9698c205cf08e6a9a2f42fa984734463291a399ee9e2bdbf3013c809e490d3a7e0c8c6158d274eae35b1abfbe357915bcd0fa27a40d4732013c8306210866587c1a]) (by decide+kernel)
def stopd8_30:=stops 40 [0x68219e91a175449fdd6044afa01432235f13d5ff211835f78c0cc9bb8a6a482fe88ef8c6508f9f7215f0de1738c14757cda47f0ff5dc31cbe8018d7c4f57fc857fc526dfa86253487f00d9af84d97f1031b789e9fedb22be6d61fc3365ce303cd3ee44bed8604e9f6fa677f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 805 1541 [0xa09e89c7ae5108a8c5f70b5f98d6b06ef19eca8694f5d4d15474575300060875183070ca0e39e23a981982d410c30c2032830f11d42a5a60b510860618260c158788cb0cc050b5083050c3d302be54eb17f70e9a7117dcc2a8eab4f505c2ffbe3e1193ada76fb55a705c966271b4c75580183b86f8b1c41415c7327a2a8e97e,0x1c0768a5ae52f983d09d40768a7a042e4beadc60c0832a790620dcc31dd53f4617835004f17700c5784210cc4b17b8ffc60ef78b714108baa61d1def0692f231708962f3191cd13ef06e108a18966f3191cd1dc77021006237c8c3d0830dacc205fbe3dc00fbea0baf6acc357d733df25515ec1507a13dde0188c315ff70bfab,0x6817c98ec45d34403bc73f10de9faf5163193e1e88421d875dfc3f2e4b9cfd09a42e6cc300412279eeed647b96d77fc05f70ff87f8ea21da1d040ee92f87a100d0f4077094c2e009e273a1bea100d42ba062298170d8e03b649a796a143d3fc67e889858e1404126a9ce61d81e99c288f71cc87753008241c825f5ae23d8877,0x6340dd6a44cb845b1052f98013cd4297ea27827f746231c710505d17ff809e4a5f1279efaa1acd013ca7e190ecbe80d7698e0c996e27e00e26a14bf513f057617a04f4d002e1d1cda582e9f85045d3700e24bf4d0b8dfdb80e250ec51c076897c2627f52dc4ff71de05a6f0c30a7f8c30c55321dd4c0209077c97c0074a0f508,0x9f05eabf850c2b0bf8c18116d0dc6c70c769df990ec404]) (by decide+kernel)
def stopd8_31:=stops 40 [0x13d5ff2304be162860b7ce63f5c00c61c8aef91e2be7221fe731fae01bbf25061030f99f2068abeb6a3fbefe42fef181aa2f71845a8d194d44fed8666a87cfafbf91045cbfbc6065eed2a2bf181d694d61fda4057d0031af89eaff912fbc6061888ff7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 718 1579 [0xb03d33831f90ff181a2d584958c7c6a2018f497cd1cc205cf5418f0b7a6cad35ac9fce3b05a6f063a2040340df6831c9d1c4bdc634351014be6043b0f449f18c087124ff01f8c76725ce3e84d1ed1b4fc638277e2798c23dcb614769fc73fc60683406332050a6031d1473a1bea7f8c0bb69a0d040c6e55ea23dc18c8814d74f,0xc8c79ddd7e6babe2bae7510826b9e8e240c8a46443900281e613da5c7398c86464228cf68c824d737c575cc4082673a98e69f57d03201550d9cc640264657ce85513c77de8572dae69fc2a98d1c42788762d7503dbd0bf473ec65e9ebb4c1ce479817fd1e1ff5c63f36f43158a386836ff6fb0d18f0e4320135c47bd6639cc3,0x79a3269d7db48f08b1f88c2fc69ef864c35111e325901928c68fcc63bdfadd5198af54b7bf9a5e8af734fad1c57103201064922dcc6403954564d0aa278776215cb673a891cf0aa61131d89eb9ea9ea30192080c8a430223c3dc63e9898ac191c80c884d7c190ec261f238e643ba98041267b4bf9227506482323957c51cc734,0x44e1a5b182efa3e5187cbd6998da77a355bf8f9c77ab41964a7e2d832c1a9023e918cae6f66e2d87a418ea19ad0375b530fa5bdeedd1cf72d97a2bc7e96f7c3711e7bc28fac77cb6a0cac53f278c98465520ca8511e329919488ca246502923871f68c64f37d374713d004f10f719c8f431d1d018c9c75f433448fbc619cd4f3,0x10ee3832d9f78e61f4432e919689ce3b0f70fa2d8cba412c8c4f63e3196f79b70cb84432d92d8cb4]) (by decide+kernel)
def stopd8_32:=stops 40 [0x6163eba3ea0a91427f2cbf4008187c7cbec7f0bf5dc6cd05c53f8088b7c6114a77105f89ec44ffc9046447320dba3417687f694e286da94de88de856e88da82a680122206be457c6dc05d82b71fc02be2045d6f42514da3fe4ec80018c0fdf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 789 1362 [0x4866322766d731d8603abfde3b0f443b1c4f568741994a3dddf0cc877b80c76462829073318f624fc605513f004b110af9ee230954408571004b141b1ec4ecdae63319a8a9986622738efbfb4f0197c833090f1980c2ad19789ccbd05e197c887477859a1865e351dea5b03cf61aa13c099807f21dd4f7065c220ff80be44298,0x815f4f8ce8467329e3351b7a8866523b53df07e3391c9738fa13066f28da7e33893bf13c423dcb7062d23b4fc19c0a06493bbc66f2219b880221f71da78026119b483361c73a7bb19a4db83359c335140339668013cbb006729ff7019a49b19a08020913c4ecf7b7eff1c4f0c2b066421cc40b482d890afa00512033391998a0,0x8681221a208e830791a1c8d0c5df2461615b8cf879fb8d0a468429e33e1a8339119ac9cfdc683234114f1a048cf8500d00467f29618688c1c55f19f88cfa5d8b1455c57d3ccc33e1e7515f19d489e7ba0d802588ae5b99d9cd3fee0ce0466c233d919e8bb37cc3d3dc679233c1c3b0c0757fbc76be89ead73433b919d88cea4c,0xc91e32611a3c8d1c468d23461184c8c08405f722e111a2cc1edc32598e420d1dcb623de45b1a20a0180c885f622e0913e116e10868735318d1c849b511847bd780686203451064a31c1700d41a248426d5a398c3b1185f4205124f04610ec35e06653505f322df113e146e068128e63b8c227087660e1bbcbd13be578f72f457,0x345943501cfc69f29034f1481a748d384195c8c9e65d003b1c34d91a689ad6590aac46993ccdf1a608206973ad418dcfc402b2131840b9e0c2199c81e99c193888f71c835ab545958d2c708b6206953acd5108c034a110ccc4d70629285c320098469322b19141cdd60479408fd064d26d69f81a488028906912868123481197,0x479c]) (by decide+kernel)
def stopd8_33:=stops 40 [0x1411314df391f7c02084a88897f7fbf0bf84e867af6e067990a3998a7514e6040bf806bf518d033d86429fc33c8043e7d0026aafb988fe13abd902fe004d5afb98a7f1352010fbe9958038d9d000c3e343ea817648cc08367a62a6283001920fdf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 734 839 [0xe0d5a406ac202fe9069c26068f3ce61d81e99c194c80b8e4069b20c7272dee35594035511035492f98068e2201aa08cc25338329101718c7034a2b0b7b8d4e500d4c440d4a759a38346905cbedb1c1a90886a3207ac0ca241a84a171497db46a2234d11069275834613087633014ce0ca041a8482e21062535321dd4d8334a5f,0xbd3470659232b15ccf71ad4a78d68457b7ce398c3b118600203501124f04610ec35e45ecd069221e8359901ac4832a9017fcd41ac880d3e4c61a448cb04654392cb2434f1e784034f1354c205cf090d20410d6241990f315f0580cfe44aa2042b80d5046a328121ac089d9b5cc067f21e82ff1069d3506af2035710c0877511e,0xd513311ec5741f8e5c2d667b0f8239c4cea3b15447bdb8ec06b926667b0fd4c62f46db82fbd97a343f84806b83adea06b44d8977d4c06b241adcabd4afc1ad8e367b586b6206b06aaa2675418b85b8b7a86c3d3170b707a639d4c01a1a5935466600d0f4c2107a23006987d0356201ab904ae16d4c1e81aa90f4675307a06aa4,0xbdc2d1af8a41e88495f42be2e168bbf9dd8aa0b66085c359a5c12dc8b92037bd5cbd1b6e1e98bd108551d88661ac1af8d4770dc743277420588371af48ffa384cfd122bfd5333c196307bebc0ee3a2b1af0e12c086bb25bbb88750ac1ae886f8102c37d70b560553df395f515d982e7b422dc761c3757c45c2d01757bd1a1ebf,0x298eea984cc45c2db7c5]) (by decide+kernel)
def stopd8_34:=stops 40 [0x6df8ea90087c7a89190cda39a832d1fc0206b861abe8e606ac2a2343fc30d92bec1e0417f28400d7ea31a37f64d7c82fd0c32810f97402bf511a172a306860b1fc02be216f68232bfbbf21b3fb0497dfd9d69fcdbc7b00282afa1580a0b44a777f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 592 1727 [0xe3614ca0f19b7d1c00c768e6086183d12b734711eea60a08e63e96f8a05133740c30a1e5dc1a819cc60dd851c380c90cc5a8efb7b4e648660f44618850c3c4211ec3150135728b742a16810dd81507a3de2a026ae516e9701357f62dd289bd3d87ba5165c09d52d1cc83a8828794161b23716a3bd4b6079ec307a07d42fd509e,0xed99ec03e9f00e612c8767b85c27f18d1c47b88762d61f9448551227531457dde43a851cc07a66d6576511447ba61e883e007f23b8e53057a9de06f83abf7853a8874776e5e8829867bec306960362045b9850d14dee155d0e87c0433df63680fad1c4e14cc0186c078ce7f6e090bbc54f1aa20a53d6e0875406ea6007738c82,0x663badf54a6021c70a7ba7a643b17b95408f61ea61f4460f4774f0ee3a916a20066261d9ee2be2bf6e87a3b82be10603b90f48f05a1f4c83fe05dcfee98305d1b572bba67fc56e2d68745eeef8b5043a803b93d85331ee738]) (by decide+kernel)
def stopd8_35:=stops 40 [0x2aac80df513191067f00d76a31a052b03f504953e806446306bb518d17e9444d742651d166fa246c0fb28dd439503aec84df4035fa8c68dfd135f2051be965fc48d0d1d05653b800a76ba57e835a113e881d54fe9ec1110eab24a797f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 675 1349 [0x8dd646ef2037714f03e1d0f8dda6df303695d3cdf1bde07cc086e9227e60d8dd076468dd846eb286ea26d91abe96f4c1ba4db98c3a73a375302eb656820f4b7007f381ba0d4e67386c19a1b9c8bef8d0064e764fe7e96f86e622a62004a3aa3f2d1986a85c181d10e8ee1bea8cc317a332a856f83d10ecccc574aa5b987623de,0x290897a6037f91bf896e37e937bdb73f4369901fca5cea2d95b1bf0dbea8aa206f622398ccc3a6f003f915be1bec886fa34c6f9281be0a3637b94f06f623791b7c37a939c6f434c6f323a00b86dc3d097688c80170c72996e9e8379140de279e54d198874d802e115be06eb23781c631ccc1b01b98885b1b43d1330c1ffdcd2b,0x8278d8e0475f68addf0870c2738531c04ec0d005136f84731be0a30e104983859cfcb71b509cd0e87c10e14451c45bef6d36b987cc21dea643821a838018e21be88dee46f4216e6c2dc3849e71c2093d1cd85a874dd1e7e0927f5107fc1c1cfb8e0c6dc1c1480ec4070434f2007f23819b7c00ec4438110c38090e740e00407f,0x1c5c82e732ff8e2c75b8374910dd07bf1c5480e287981f0e87fbf8b656808271be340381f316c438910076238890d1c1c4c860f41c38d4c0e2443d007f23871c02e140e2270a5c39a402e1263a0e20470f2870e26c05c22b1dd51dc31aa601c208e1a79fdcd83829365cd003b1a89037d91be4986f520b5e6e7e8cb73b7163ff,0xa849b4071c280140d448053260e70d9853ab41c6c8e346dc719238c1]) (by decide+kernel)
def stopd8_36:=stops 40 [0x22f4feffd6509bf8a3abe1febb863845f56dc3f806bed1bff8a4dbf5044a7f0fe01b35f09b4fed8436f0f308beb0c87f6c13a10fb7d3e87f00b1af85ea7f0049afde5fc2e51d26f44c6421ec26b412744463062263265263662c61220c1b94102cc18b08fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 523 1821 [0x4b7354c5a6801d88876fb08773002812df9d58e802814e6c563b8c618aa303647ea89df2bc05a8aa304808f260b7571c0677e95f569ce65b89fa1d0f85158af980104d4e60e513c3b7a71aefe1f306a86cc51229ac3e85a993d3d16d4705ab016a153d1bb69a3803f92e0280fe447339d1b49d145d83b739803d92e127005038,0x347b30b204e1eb98a050211aa7eb35bd11b987d1580060865e841820753058e108c3d19d4c155456810c46e184e0be874c76a4b57adca8bd11815807ca5e89193d0bf473d1687a7b8d2f46fdab473dd687a33a983d003a821d4f49a3e8d734c14b0e38917a200f82d1cf49a5b8628ac3f49b1c6625780430a6142de394c4041d,0x1e88c8017085e8e388b729d40790c71043e4b748be19f80f09efe043a5538e3b0f4f59a3b8100d0c1e9ebb4661a38874770ff1902da92f473d868ef5258843b8154371c4cf086240500649840bf7a985cda04]) (by decide+kernel)
def stopd8_37:=stops 40 [0x1628616f22d5fdff5bfeffdccdfdce422fda87a68d363b3a8c445fed2a33f0eb426faff687d2df44ed3fbff6029a399843e54087f0089afe84f4bfbfeb7fdffb81bf968845fa88ae51a32f448fe019118c1935f14d4909fd12df64e6e10ffd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 664 1238 [0x83831a839e1199ee3ba1d088e80447b8af85f398aef6de8d1d96f902dbcbe3b2dea6073d20e524bc1b99803a41dc57c987b83a098e20bc5baa7b80289b7a981d00880104a39e1cfc8e7c56486de236b926020904e807c1cf48ac2fe6a8ee18dc35a3b1b58e407b397ea07ea602fde4dbd5a33daf8be39e156f1c450402e12998,0x70fc2faffdf807ea607082375930874d23a6132265f04e807c01708e9679e9d4c3e83a511d248b8e565bfc2771d2083a39c6b717005c26be4fd09090a5dbd31d1898715227e81bf1d14a1c508205d7d2de9ee7bcdb5116f8997c6fc06ea29fdecd29e7639ffc2880170c72980e0e454d1eeadc74420b8e784c3a19662a88f70f,0xafc300ea4430873d26f3b8bab0bcc19135cc1c288dda42fa2feac75123a811dc080f672f827403e0b9b40e7251ecc0a2241d3ca040281a9a388c80140d44ad983d1ff6a399b31cc819a97b3035b146d6045b0fbb8e0046e8217c74e2095ff71d2c8e8c4e7902dbcbf515c74425b83a71398ac2fe38491bb09dfd47472b238a1e,0xba443a0901cb08e185716c719895e8e130bf51d1c2c8ddc73b1b64932fd40fd4c6aa154c230eb8475b2870b23ad1303ac9075822005020db079cd739835b910b8a5db1d5ce10dde4e66005020eac41bb896c7553506e02957e18978754213122fe661d489cc57cec72bf1d4c82005031cd1c407d61f40198b3a88570f84d28e2,0x8e2e0d2dc30e]) (by decide+kernel)
def stopd8_38:=stops 40 [0xf1030d6aef51e2a345458a891fc039dabf50e1fc38d9d19198106cf4c54c50c90d7c405ae840b5f7ee9608c7435611950a8e8ccc2280541a5f548a13f801016fa1029fdffa00b043e19987f00218f85faee36682e21116e43fc45006010fdf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 753 1793 [0xfa208c3d1184807f222df003f940ef1c45ba14733f4afccb7119f9b9a78903b3073045bb701d9887fc76523b211d8c8ec4473723b09e55a3b011368c8f891868e72cd198630aa72ed368c9643b9817ba987d075f21cc34407ea60c23996c3d2df9a6ea83af11cf4cb850365e899cb2f44ee2e610efdea60f7075d21412014498,0x388108e71dd8a19e1dd482e8103ba1772e00d4456e2d6ee081dcc8ee447713b03b81aa03608b731fa631cea00f6476f23e83b7101db488775307a308c763b610c0ebc43936f68d3f1a88f203d9f58257d58ed6476a351d03e21615f103a114830ed2476823869c4a335f28ded5a2e01fa8e935acb716c80762900fe407673530,0x7c765bd4c5b88712200ec478c23c590c5e83ba11f41e288900ec41201a8e007f387612878928788203c391e189878523c210c870523c1901d8a1e0880f024780221dfcf24d10ee070eda71cd1b16400f6477e23b711df4eb71df08ef6447332376e3bd11de483bc1ecdb93b40ede52d61801ec8eee7090ec041086301dc8816a,0x6883c318e538cc0eca478523be10be3a714affb8f324798273c080f672fd4571e5c96e0ec8479621c7b7b068eec477328671c18d9f5a57fdc79523ca1a8ae0f266dcc0ec67dc57c79220f1a4c7330f22479023c2100648ef64dc837b168f1e4b7170570407ad60ec4478e23c691d009ee2be6a9cf926f66d30ee450d23851b39,0x900251d7098f3e41e789842d776a13399831ae23988404c4fcc3e84c477f0c73308e60879623c710789206e3899878ee081e748b9843bf7a9907fc1d9897a0f3840788203cd90f4c1e83c392f41db88568f023dc1e]) (by decide+kernel)
def stopd8_39:=stops 40 [0x10a7c29c6cd2a843fc45be01e31398fd700ddf9283080a73ecf53e1fc3340a73eef53a2a6c3f86f0d9c51d5f0c70a75f6a643f80a4d7f5053a54b87f0cd829cfb3d4a8a93088bfd42fcafe927f009108fad12be8fa3f802bd57d87c7f107795eb44a911fcaf7c26f9c8015f1035aff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 400 1950 [0x8bd307a212a92f1fa0061840ba71c284ea210c3060b5f861f456de8ac7d158130c630ec7d325515ea9ccc5e850c85515e13cc5b30ec553988761e9af5316d3ea235c4fcc0eca62a9cc5cc03100875102ea2c5a8ee21d11eea2c505d4b61e8b20bea2c0aa0bd7c2108b68770aa60988e627a981623983d01a8510e8841e88f618,0x11c10ea62888f50d830c1e8ef8c2308f7ac3d1dc43a23dd4587d31843e9843b4f6f49723e384d5e996c030f440e1e8e279fa2a8aa68e6bc730513c3d138783d099ccc5e883d11811cc3d0989f983d116cc1e9]) (by decide+kernel)
def stopd8_40:=stops 40 [0xf8d7c3d57f1d1589efe05ea3118fee0be80f8d7c3d57f4e141d1249efe5e46211fc4c5c2fb5562aa47f0b313157ea9c7f74262b7d528fee7e9546815696102345657773f1fc685577f325d3ddfcc3a472d771a12f92e87f63963fac20e9248ee14e1c6c47d200df73d7f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 462 1959 [0x5b2d4c1e81ba129860f4c16cb5307a22d98456f3df0bee5767fa10830caeea8418fa144ee4201fe58f806ea3240ff30574ca3e3fc50caac74a9bd7be7bbb767f97a4bd507f963e01ba240ff100183a47c40ffa8817ec76a147d0a2776112c447c40ff29b8e81352e87633ec27a0986f88779fc70a22d8ec5539863998118e660,0x8418fa20618a5e8aa078418fa206183cb835ddd50438e628ae5271c44b0f9794c5268dcd7108032a843a841d440c40ba0587a06ec75e284c0830d6e840e398166e6c0b16b8e8526e944228226184303e2a0d742b96df2d9bba8b7a188966e2a88563a6045b3544218e86045b0c0a987a22df07523eaf06a60b1545523eac3d30,0x38e0861e81bb9a]) (by decide+kernel)
def stopd8_41:=stops 40 [0x160abe76e3f87af64feafc3f80f8d7c3d57f2c160afb148ff391f7c00b6a55e8abb0c4e3f807414be1eb513fab91ffe664fa5824d05b51f03ad2adc3f80f8d7c3d57f2c14497fe6846251ff017d01f1af87ab247c909fc0270abf56a3fce47df003a295662ac45578aad7f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 526 1987 [0x32f98a61d8a3885a3861870d7493fc3b010c09a7e9c420430d7a9df94452609f949e2f4d617e6b80750981e734210ec7d35943d10843b0e4ceff89ac8421d8fa6b15446102e78473027cc5e168484e220c3406610ce3befcf107abeefe608f613042154421dd71af5427cf04f08760799f535c57f7cc7622889827e1e8ec9f7f,0xc92f8ed7b82b886605c6f05938e6b2a1daa88f78e4b82f5d07f0ed5417af4ca3e88b7ae14ea13102f01499437823b000c30fa2ceea20f444cd1c27503f83dc57765bd700f94988a2bdbd4b66ee87a68e2261afcf5427cf9e2bc3cd73f4d8c240788771cd65e84c354c3b0f4288c899af54c239980310ec46010d018751089a14,0x16550dfd4be0464b18166764f9d4c9bfa165b8e8dfc167b0764f98874d7c1e84c308401ab800]) (by decide+kernel)
def stopd8_42:=stops 40 [0x18c43178fe00d1d5fad1159e3fce47df00bff241020ab7d668acb0105688c5a3fce47df00bfac219924bdd648ac7158a2b0c7f00aff2410406b7d608fe406493dba1a1db9233020d9e98a98a0c03e483ebee861f1527f79f001eabf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 478 1990 [0x943f09a88c2059340fc04be61f58c710fa250b821806f6407df3aa605e45b9af0843ea90130c707de221f7484d61f6ca20c01308fb84037a3ac7d431c43e81c2e3ed903d0843b1f4d62318473304d1ec037929541f68d4464844cd785881f64a1f6080fae47d623ea91f50a8f40d5e83e61cc97160fa64398c0f9845941209f3,0x8931fa48af6fd4b66eed417b0876205ed53276210787a6a83f4137c20586faa13d51dc47bc3b8e134fa84f0fce63888f0d5111e187e731c44786a9840b111fc18e60b308e66161843f2905c574dfc1f748fcc44ec46f983ec907e525e83f211f41f8c861087d82ae00324be3b47bd41f88881725c164e39ac7d7218762d603e5,0xfde5bf8b11ec1dc7ee31c269e1e987d31fa2b8e1305ec3f5930ec1fb4931fb080fd443893aa2bd45954c3b4f10cc9d4d7c3f59a89e01c41c8981be04f15dd96f5c0dc1138e6be1fa]) (by decide+kernel)
def stopd8_43:=stops 40 [0x17abfb834beade8adb1fc2cd5f2e734bed6c87f00d7c4126df78d256b8113191067f00d7da2ff2889af96349fde7c0048a7f5aa3ff64fd11048b2468a6d18cd162125fc813f00122a7cd14da5698fe00b7d5f7451fd82bed0ff2df28800afb44205baff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 512 2030 [0xd1da788166be297a144ef8a08760ee212773087607acf5535cd7fd99e5048124f40b2e288f75315bd0b1c286284c3277550a18166e67723f623c2879438a3511cea0bc6fd7a24f0bf5fa99f509e102040b0c3b88f61840b26ef8bd03c3021be9e3087d15444d08a7acb1c6fe0b312e5077516267b105fac389077aa89dc5637f,0x780e30d79b8cc7e88176f8b144193be0b5038b3ae08166f8a0809bfa1be0552d86be481f7e9d09e85780412039653c5618263381bf1102c40783d053ce63e885b7e2a45e9e03964df05a19c0434526de89f1c0fc14037d214d141cb393ce62041de8010ce160de504e9d3a86e191f01d869f446e0df0f3042c00c20c77319ddb,0xfa2a85e62a286ba3718cf6f884f197d4966f5038d25e5e86e3b87d3470997a2bd535c43b8261810c0c31202b3881]) (by decide+kernel)
def stopd8_44:=stops 40 [0x1d24923dc66041b3d31531432430205858d31d1518d511fc803a3a5f54810280058d1f11fc3f8010c3c4e4d257387f11d8d1f2fae50fe0181a3ebf5c63fbfee63495c201d6827686900d1f2b7c3f8044d7f42feffb80d256e87f00c9afc84fe01af885868fef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 618 2064 [0x4b61afaa0782d7a99e9e84d0919faa13de182405c89883c35440ba88f66c16e10bcdf0f7530de423000d0204330cc6e3044c42c31639c188d81e268bfd42f28651c2e2fd13a8ef950a0348aa03102784ea3bf509e1bd3d11cc1e82623044d0eea0b0f443a0e5944d1eea0785a81c790f4281a8c102cc40918e071c43d0a08166,0xa1c194a233081077a1bfe16050d41986f1086fe2ce65861aa610fa2a889a114f5b58dbf82cc4b941dc7039421c111091302a0599024f1f451c54c31837c169e1e8ece753542854e9f507c1a7bedbb03439321c090a152e6a6356c66dad18c685c7ea8ef503913ae9e8ac583d30fa6b8b07a6be058302c33b9a388164b98994d5,0x4710ff43a60e0e38b233f42881618e0c47b823025919a388164b9898cfc360c0c46909ccae3044cc2058786e0c2601cb90e1cac8de46b5abcd8118baa96f81502cdc18883a89390601cb10e18aa8c106f8816904cd0c26503c572df11cc3832aa3731a2fab6d7b18b8ec4fa82cd0c7d15c63e88551216197069cc070a53c1650]) (by decide+kernel)
def stopd8_45:=stops 40 [0x122230444af900e54685e43952bbc3f805befdb2889af960e540bc94404ca07dafe1ca3ae9ece84a27f0035eafba68102fe006bdafba68ff28896d8d796404ca0bfa091a07dafe35f093d940854fee09f57daed1fdd13eadf5d63fac42466aafd748fee96493bac4249c6fb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 649 2097 [0xba66c4fc3be3b1f441f94ea20f449d86e702612cefe9e5cfc3d16c3ba8801c48a134408684f03653c051dcb30842038ffd426dd4da8ece72ef600e97fe61d87f876dc52d0ece61c40192ea07e38aa4b0f9a38b11f1021885a3d995e08f88160cc74bd0a277210543a47ede391f333a82cdc763e3e881fe6e3a3e89dd1f8e331d,0xc963bc01c01d350a53a89e6ffef1f45acd805538764ff4cc6bc2308e61d2019c802a9a663d802a94f1d9fa6386694c01388743b8e27a26019b007121a3821a7bb112cc3e98038632e751d82dcc6f0e6098a64fe2453013093f81dbd2de398c00aa43582317a5311cf5d31da7cba989fe388762a98c00aa759aa60e82222ed644,0xa2bdbe7603493230c76534f114c061d31ddb8cf519880074886a436f06a103f652996eb7ffb9614312cf60221a60727f4f0154a049e540962d3a882e8e73fb008e28e650e24f29e5ec0154e1286dbadb6e1ef27cfe1c3d34a695f980154e96d008e34fd827a3002a91da7ed3d1b5f4c80154a1da00802a998d7a9827bb041e94,0x4713ea639d6067525b39b00553acc292dbc5b6e706d9681a73de02a9dcf526854ec5505a7b38a]) (by decide+kernel)
def stopd8_46:=stops 40 [0x582651f94e09fc00bfabe27e02fed112040817f002fed7c4fd3fc459e2fe89afa409440bf964fe015f0cbb9012347530ea21fc035f60b5ca226be5848d0ea6451d453f891972a77001f6afba78fef177a841f6d10ee43f800fb6bee9e9fd8357a8bfc3ed135f3b92882c7f87d96da772a928ef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 644 2111 [0x820e9e0e65e85045b30731f447b16013ce0bdeafa4575215ea2798a2004f3530afdba2c004311d9b00289529b6e12e215cdd44730aa2f44f30ae7336170757efa62e7529a2e1f067eebb4f1f4400a2452db1c288a06e38ed3c495f530f87653347a2109e3bd6630ee38aa011e54a684b81b0c21d32db8973aa65e88b65a8eedc,0xd4769efe81f889c71da7d443b00fe98783be635500219a98c77d50530a3b13c0332c8d102c6f30502c710b5d3f0fa55089fc301bd44f1d27f0262797a7b1f4535afe886f4f5cc30539e987a3bb714d697a2c12c4fc7d13cd1c51c43b5918c227f4f5cc302127a23989ebe88c23f44278877de1a9b876f6c473100878473308f7,0xda7f3001e0e30ec35ac0903a99002a9c3b12c2cdeb00552006dfc421689719ddab82e3788588832633e760b6fc1cd92b7f04be8ad008645d4c202af61f5d5bb7f0c0b010ce0e6889190847ba883d0bc13e5a9ed093e4ea3be815ea88010ca9713e37f00e38907883f0f4aa1531d9437c407fb1df558551bfaa607c13019cf7db,0x2a751]) (by decide+kernel)
def stopd8_47:=stops 40 [0x9226bf797f26757dd1de5372fb5e218f43fc46303102888f97c023f111822257c804ca7ed0e6a31d97f00a7c26512df2839a9fe223057de2065fd12bf491b22c4b0811a849046d044507e4b235c10724ff7fd2c102ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 867 2128 [0x9a1d043b2f7d46fe18c77d547298618ec1084aa3433bc89fcccc55db6eb986313f8843b0c639aaad09710ecd99140078250e72e01548efd82005532a319d536ad2dc09bacdf28d00553539882fe0b05c740228fb001e0e30ec35802a919ca6c320154e1d803c1c5331af54c4fe08769e8ce6cf63bd751d88473118c93d18e660,0xd820c55a67e18010c8ec114e6186fe5c61d88025082078a003a4a77d4c49a93d47633c7860e61d531411ac4633abed5ddb8834cff5e3d800e9007329c9fea7377511de228dff0ec9fc7d298ec9fc15337d3d4765e96e67e627f1db3f394e76e3b02e7e0a9861d93f97a609fcc7e98a21d9b0f4c6ca7300648eea00864a229cc1,0xda50f8b4ea27f30a2c5c0271403790a62f79008253ccb537196db8027110201bc86116e53f6009c4b1c2800ce401bcd304f2c70afe997ba89e090addbd1da7a1dc7302372d072997a737793d300ce714c4213c77dedfc583691beb3b7166d3d69e05a311fa3b010ccba021ca7760219e716a66caa5d656e28ddb9eb77a8e948d,0x6988a60590ea7861f40e9bfa15827e0a2412e535df87d10edb874043918f6a7e9f58a66ea406f63001d200e646753bf0e9f98461213e1229a2a710b7371d6dbf6cd41ce9760369051f6ec1c069e90903298dfd3f08a738531d88e681dbe043367e701cca0830eb7371d6800e941ce176b2019cef680073253670e7b70a9e73e5,0x54437b3083c90313fa894729d4b70b51288ea2c631fa22dc43b0e1ceccbd1ddbdb281449e3a623ddb8539cacd3467bb7b6639d9d4766308a76e1]) (by decide+kernel)
def stopd8_48:=stops 40 [0x3ad0899e91d0c8a263a12d6174b5f7eee06be5a2899740311526bfa97f27928afd7d8af90fe01b35f09b3fca1f7abec862bdc3f8058d7c2f57f3ed37ca385f529c32087f00c4561af970afe46e515faf515e61fc0046b5f1b15fc2cca2bec7e1d543f802450fdf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 617 2171 [0x122249bcba8ebb222098486366615ba9655471db352c88724b3110c4769882de5d454d0ec88525e984209a1d0f45aed8531d97a6046a8874774c7d29c70988b711108449e8441910ee986347154a621d870420f4774f3aa5910644441111a982d2f1551c774d4b67ce0888027300648ec881286f21fc8887d2731f46621d97bc,0x94b22488cc0be9fb3d466911227550539627eed7d29eb223c8dfc7644816f416205898aea2d6de447910a387a310eca6830258102c774cbd29d4a6213c6fe4471a886f4f4223088774c088e2612a94c43b4fd4d4d0111a55cba8ebb22309888b221da6a59551c774d4bef42220dbae6876110e53c461471546621d8733340445,0x79f6bb01cca272fbf03c675cdac83722697f3f403997600d04165b9751d7644c9426f39183d469a7a1128401ea214ce7111304dc963a76307a4dbd4c8897227f1c413a84499007a485bd44ba369a7e246e38cc975318dce89e1f443bd600e92fd746912c5bf22549128489332dd89f984f81e33b22d33f90f5800e913e21bca6,0x1539c89c23ba82f05b40973cb00732738c675c9ac7b7216d4407eff073c407321f9cee63089b3cc39df844d11fc716301eb2ee39803f42d0f446444a922489df83d6]) (by decide+kernel)
def stopd8_49:=stops 40 [0xc02c58f9eedf30c1a78e9a5f0a360b1b065d00f185c66f940ab5f6c1458187f0019afbdf8a5fe62be911fed714429d09121fe2318545be53320c38b010ff118c1af8668dfde340eb5be504ed2bfc57e87fe4c0d567663c6066342888fdf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 790 2205 [0xba78398754c504626da33b34d6ddba3b4cff580e64f660596c01a0d475de37aea63d8ed33f392ea73ef8e2154473e3183d358ec975113f884fa88413553987af4169e88a4b298ecb509a289fdb86c371dd4d1cd15a08371f44513f77a82c007321438de5352cab436be8ca2421947699d40fa78deba98f63b4cfce01006a73ef,0xc7302c76a3ba61e84f021a1d89e1ea07d49614118c239870992c5810d0ecb70e09d540f6e5a4be782fafe2b8bae6ecb2c3f05e1d52c04e2ef2e7c93b272c041207999c6b72dd21a5fcfe5a0138d46703c43aed4b44b005523b4c44bb78e613c406c7637d4c5a893e8b653493e6ce65b8ef581c1210c5d4dcecfa434abbe3f5f2,0xfa06ae1401d23b1bc1981ea192d835dede3319f5568af0198763782f5c62bd307bc959948d183bb9457281e0f71a6150ec1988108c9f0a215c25c6210876a981c400f269e26afdf1cc3a37e78ea3ba651dc25c74d4b2e27bbcaee2bca8c0f3dd32f45c18ee3e98765e88c23d94c0f1deb2a26307c194571da67b04f0a789abf7,0xd44158d198ca141003d18b1ab6c9bae344be21cf9971d4ab185a853a47e63ff185b83e45d8b4f51df12e9f971ca518de0f89a751182988641c726068eedc28a9474d4b114e70a751ddb88a738530b7768b61e9ab343d10af83b9aa0b04019cc307387a2007920ef51d7614422b19423303e06df02f47116edc35443b4c47bc9b,0x239e393334774c01e49be0a93]) (by decide+kernel)
def stopd8_50:=stops 40 [0x2c542a11f8b4464d1fc02bfc93b23c5fd62121255edc12533146110b132125b114fe0139d5fb0f1fd39c927b75d0031d466077a802a63a50d7dfba102d7c9b4035d0e3434b57c4e4a25868b0b04e53fca095afb6122c1c7f113408328df]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 603 2244 [0xc41d090080284f9699c3cd80fa91dcb670f4551dd4c4e8ea16a01004c6a8ef584e8c7620090221194f8c76842154e66a11d4766a8829bbc225ab6fe235443a3ba75104621da778e23d8876531f4a609e22dc7d10ec665e9801d88228d9ec00ec41f436f8b7aa330c0874c23dea8043907cc96c9673a78a6539cdc97510e8eedc,0xffebc16e794734b8374de64fe20bf82c42bfb5ccbd03c575e93be2553dab042066896274306399847310874c37d44a58dfc1f734c1bcbd298837d03b6fe1e8900431007d8a1bcdc963b6e68e20404312f42dbae68021898b63e9854c0b51de055113a38e639ea3bc4b5b5d42bbc2f0aa5b260401004c32c0f19db86baadd89ba,0x1511aa07f0fa203f1cc5e88f62c502899ba1e8efa0e79712720c3186378de684ec5505d7e15d73a88c12e4b0f4561e88a731f4c203e8012887a228e860a8435ed982b774314573db3779b3c71095441ce9372de7bd8fff6407175f82dcf23146e5bcc3dac90b2c0]) (by decide+kernel)
def stopd8_51:=stops 40 [0x16423fc809dafd802aa8ffd19198a98a16f800815ba14a256bed8f8fe15614abed8e861316361fc0526bfa82952c643f806cd7c26c29519543f8058d7c2f57f7014abeb2987f0049afde5fdd1de14bb97d6511fc023f491b22c4241fa9fc0274abec9e09d2d12c5c7f7572007e2df]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 473 2257 [0x38e0878bd084753140846266625e28b830660b4bc001d410ea106108c3d0ec71c30cc16a108e384a30c1408466a67b12bc1419ec4633ddb982f875333744f513bb10cc350d407523cae6379e28fa1638aa2b0c51f42d4c15bd0b1c2862816a143d0b1c2985cc03a886f1081618b51dea23d86041786a84f0fa239e2d8876202e,0x1558115f981be38b838e26fe60f4f0d004312f42c70b902e0ea2108231180110d42bb8e61d86f5870780b510ec02008847e3ef38304239d4b7411868e23540fea94d0c78117a2bc28e240ed379cb03c16e784733c30f400c480586287a7861e85587d1588031bea7875043a980a3e9e1d4c051df8e7074d4ba9e187a1e8c3d00,0x1500d021502014ce0f45aa153eb083986327d]) (by decide+kernel)
def stopd8_52:=stops 40 [0x7be86e3fbc5dd11161b2465902c68a8208d68888c111236218b58bfbdf18902c83365fc50c5559fd95a394a594a593a23aa592a7fcc2aaafb498d98b1848830b2162a0cda1a28ff80399f8b5a04fa591a0f393a21005ecfff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 595 1814 [0x38608f9247c1038170930846367b23dceb0b7c8ecc9f364fe205d40e47467e023d4c731ec23d880b88bfe1f47120140a4f87a60a7e993e47a1c11e4798bfc3e41cb89fc761bbf375007223b8efc27f0403712c70041280074d7e0ea14fa17740154872f4064ca7f37a53040accf970afa85023d4d442117fc305411e84c50386,0xcce6f9d437c16738ae00f044ecbcc3d108e709002071d98c73a93f811f85002810f423fc8240299319bd10616c11f679874f4d510ecc610aa4fe1c49f14e0d23c8fe288fd23a2f8019493f87a939b440b3f1fa20562c3e8542a847e1400a64d1c9f1a2057ff5448e753047d958101cd82e422b41c47bd50385c6701711447d10,0xee981212708763e84859a8485154f54420f443b153e63b8484951c57c74e621dd4c2bf6e880e7e8900ec43544609082900d452a78108fd10ec30120e6a120c443b8e25ef5307a610ec424ce2fac9ffbe384821119f5347090329e8482900964e97c6037c9042120655fdf30df240884809573d803c1765e6aa2108c0a5d003c1,0xa8b9895f3dddba7e88c3e8]) (by decide+kernel)
def stopd8_53:=stops 40 [0x24b1bbbc24feee4fe3264881f7d709236202fac65b248a48d9162121b946150ff118c1889afd263662c6125fe582659f88da3c2c222c785b831b0e4aff20102bf4b162a083a3a5978fe1922d77b2d02c3368735432d465720ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 627 2294 [0x1e09be2b2fe3a2e1c044200f0500885122843a001e0e4155913f81401308804c28244c80aa438947a122443a320e61814729860911207674f2f4a60086707160efc9f4c24408aea13e64879a9af87d0988e751530243882090d22e01d3bcb25de189ff07a20e8771ca60af53bea2a88388ef08ff38f600a6490c387d117fc0a6,0x1b8c703f7fdf4c578d806e27303d457806e26fa49e48e903abdbe01b8848e10e61c91b220e03912468923255d01f9db8e81c9182093fa61229e2450922642448f3004921f4713e2102b004332e27ea3aad0243882403d9113f8613acd407b730ec3408f218245c848b10915203c175da211222467243486c2400803a4f602210,0x422dc761c37043a48613090824b09256419862f4407c3e0384951014c81fc1e84949480532183d1125043d29861f4249cd4cbe849318e124a704921a84919a849111f424849851cd2e843a6de64fe20bf82c42bfb5cf0213c09172b28e078e0086712406a123e5fd316e9f15c91621c751b5377e6ea10ed2454800e94f923c40,0x1e8cc4b00299aa30b9c3751c248896e51b491932e084ae2feca00a659883e3a80532224c480299093024979370c8014ca0f983d1080b138c7ba96f2e805335092e35092d2900a66398014ca10a388c225c319982e0579]) (by decide+kernel)
def stopd8_54:=stops 40 [0x1a4a7f0ca6d4977900f3436b35471b13c6c402c2ed43ed44ed41bd5fdff5bfee181964161f7d70813c201f2c4951feb2c3772372096663fbef859904b310fef1819811a49bbbc25799f933a1f9a7f24172dbd3ad7f7ef77fba2440fef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 627 2345 [0x507024f092644dc24c487c92e2080e3e98bd3193e9e88421d8709402aa624fcac893e26662024f4870c127863849810282402c958112764100b24093a2049c90c00b2507a6024e0926e4153819be2b441d1150188d56918c936220935249a142b10a5cf6ca33f4a612665085647e5d0578b12644402c9051c24bc925a5995398,0x98bfe12864317a22ff8128a435ffa9840b8210841aa9f11a60450e10876837c842f95d730e242c80f87c7e88bfe1f09452180fabfe1825108fa22ff8128643609412190ec414cc3e9a38876012d1c08421d9a38876239e9f4d50942224f466643f9be0250482c0a39825c19c0cdf15a203a33019aada8b0212baf71c48481027,0x5a25349815458c2a94e5c33e384a61119e60cf424ce1854cd02b7c2682e0feac4003a4761c48578dfcfa94cc7e88561f0af17a2a98c210ec3a30877846252c86252887c44a490e63f425208128e4304a31107a2b058bfe204098346934846190e893c6af81172ca32ffb310e87c11525ff8e2a88115280448aa96f2e5ff4f40f,0x400b26a2094f228e2b304a711002c91f4f05b510af471]) (by decide+kernel)
def stopd8_55:=stops 40 [0xd3ada1719fe402ad7db3b1fc527efbf317f7fb48bfbfdae20895e00c898322825a4d8860447c70810aea59ca247f88c60d7c32ff6489afa77a1aaa117a59bafeeb55267e4f287ea841644081d1a75943ef42ef20ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 669 2384 [0x634041283ef7c0e611204610ec388c5e98e6054fb7a143e20a1cc8484f100625cf80e4fe6a89014e7c009c4761d06d523e0340cc462a71454df99aac6703a42aa33d5a2042c5510b1be46faf61ea223c50c7d1587a610ec382a63e88a732f4560828a38acc9e8810ac308c2b33c11919e92bc8c61dea995a287317a6108769f0,0xcdeac601484a838604a9b649682e01124457f29d4173590617fbf04f8af0e87c089200ca522f8075fffbf300ca45aa1430213ea9b451936496fdcdefc05f3ff2879fc550597ece2a8eb7fbbf9fe326d4ddfb7e08a9fa883007a88775137e1df8ec48efc42f94fe2eff0464dfb5a2c95bf710ec388c5043a093e61d878e16a6df,0x4e7aa3bd4b67b0c28e20e72329a0ad1db7185e12f9c5420e531d85e12f1caa012863883a10534ed4ba0ef0415a09e34f84b187a04ba43d0a050c142ab8ca680342f3de003a72182eaa003a43802c959182cef1082f3de4530e61d8e88f78001d3b17f2688137bf41c5fdca20dcc3c7328907a20405a9f04acbd11474405a418,0x351301f3d853052f8407d53281c321d98400c44450770c1904684c]) (by decide+kernel)
def stopd8_56:=stops 40 [0xb471fe2230226b44afda28b4316823fbc5dd111fbb24b3f0888c11e2225fe923fdb65fdfed62fe4849d7b7049cebd185c10c4849ecf53fd223c7249ecabd0a9d3fb00b163f7bbfcc306de46a83a6bfbc60fe851a7f1636040ffd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 631 2413 [0x34213e18c1f6d5243457120b874c55804a110b6bba91a2991721586b8e5c0988870b1cd4c49f318425aec2a10ac6f9713e28e2978e10661a1d870a667f4a621d8e53425b463c1cca07006a3551ce70de5cc1f007f3512a9a6357413090e630e87ca6806a35139ba1d883a3598578e074a554d6aa2665340351028801a8821d98,0x80f9fa0862743000fc4a7b66e80ae4e719a01bcbb671292da9f86402b9309e2114dde01bc89f80ae7de037ac057200de476968e17e6d00379d7804e28e701bcea6ce624c6f7f40271762788b729fbefe5e88c1e8aebc2fc4aa7b571c42066144e86120460f429b8e98bd0a62f429818310ec4530480622b00c44a2a0c4083066,0xa3bb701cc8cd9cdc9cd4ff1ec00748039929d4b70769faa9801548ed3f69f509e0f44738ec3dc03e203f8fd199542b7d510eea20f74aa5bc700662266e98495a19c43bef2f4409e1e8ac119e5587d114751843bef0a668e203e80128afa2b451d0c1e9843b1096c1ac13cbd29e7aa667abafc5f97f561e8ac10b47005e2cdd0c,0x5335333772a8ec569edfc4539c29d443]) (by decide+kernel)
def stopd8_57:=stops 40 [0xeac26f9c8fbe010425446888919278409ddc96aa1b85f52d4c3f806be11a49bbde5fc2e51d6e46f00326d7d274922f2fe1728e864d060ef10f0a35f6d447f0ab10f5f6d3c348ee891fe2318199087a23ebf69a2d2c7f7021ebeda48fee8ef10fdcfd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 598 2424 [0x9154018892fc6dd02c25f4895ea8a980351b725f0807c01a8d4460f700fd4a64bd9c08bd15e006520b8cc01bcb3b7f24b500ca406f3858a6813f0c3b0e0b5b89f97a5310ec388c4bf9043a093e21d870481192f61c460f4571c54ccf563e97fd99441fc3e97fcccc76a4b0fe1f40164d3104bd1f6152bd5133005336e7b00f98,0xe7665300fa261880299098524c2103b531c4cc302261c89130c130c64463e999ad83e029944c29e7526347b429b1db880df1308522546209d1b3a9ec7d03b3213066a130252014c81da134709823509802900a66398260cd42608c703b2212e3a883d005322c246460ec488b73de26048130044cc170ec08a6474cf6ad0844bf,0x98521205a94029940032477af03317546100331b7307a128d3f1a248d2a84243b4cc098f351dc371d47b17103fe660b098e21be0c4c692630a7722792b83a7e9905e8f6603f5b913413164592162996e08bd302678f75347113144b7510e84c498e21586e7e88421dcd7d5005320bb315c03e029902c882433551d303b2620d4,0x4f4561e805b100532cc1715edc014cdb100a6498f294739c66600532132249903a5d2b]) (by decide+kernel)
def stopd8_58:=stops 40 [0x344448c96f7eb5c811a8cca843eb78074af8868fe21056cef74d17f7f6b87f7ebf04e82756f21f0fe01a7886b6f5cdac2349367bc5bc03a6be21a9fdd086deef70ce9b3ae2f7e1813a49b5de3fdd05ca37806ae13ab1b98de9243c4ee00935b0b9b0ef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 624 940 [0x99921e84c991223e206782670895426608b5c99226e4da88f82c0df04cd90e4da223e04cd11fcc2f92dbda8d4da06faa47c3c965f523cdc7704cc9266087932e48f932c48fd7378e208f9b7b4166ee97a132a426509b91f260b37c132649922241e88411f11ba35446116c8feb9bd4288e61e9b5d2312c11bc73471548f9a398,0xe6163aa38902e3f93d23e8ca1a26a4883cb64d41269c934c42694ab8e13a8a391fa782ff64d2109a328af4624ccd416210eab2688933249a124cf9353691f19876c498424c0909a221e84cc1026688fe62678888f9a9b43709a12226748adf23fae6e01e22680d456133e499e24ce924c88ccd4da47c0f92564267088266cc70,0xf136449b12579893534cb63d4131ed584d79c338ed6a6d26b08aa2a88e7a82e3e4e5c67c4d81e64d210171fa682bc9af353612c0cf559257f0bd73550135c49ad3893321c5c7d5a01fc9ac350582a96f822d889ab2239cc7b042e90b268c84d5115c7f5f403fc7c7d09895d442111f3181087f0bea7b08feded16e8242d723e1,0x3d3d96c9ba282f1fea7b1f421f881326e496e02c3d114ea7b09b822ea13c3e8ab8447c93834c2ff62c9b7218bd111f3f4c083d093734f542ff65b26d897a2b09b5222bd1368441366442d1ecca]) (by decide+kernel)
def stopd8_59:=stops 40 [0xb324af8ce8fef3e013f888197f685fdea496b21799a52d5c199d05f53f8063e1895e3eee5426f75d1fc023226757cc347f007e6afa499fcf0cde7823f846a6f00d3c2349367bc9bc3120b93e67009d6afa489fdd1bcd342478ff391f3c02086a06a93aa8ef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 539 2491 [0x841b888f93c2ea200ea00b2443305058112d022dab000b241205e400b26982f61e982a4112d3d8114da660f4c854d0754405922c0c3c8b5447c541d8600b24a16c317c1d1ed15dc8a4440ea4c711b4d1416dbad4d05850164865856f91f16ad94271955eb80b2410b10847b1fc5d00b245e069c219a95821fc3d159fa13028ac,0xcac510600fa7c5803a8c1a5d1ba8d3303b831e395191f3985041e8aa2c28f8837c0aa6400b26982f71c47b00532ccc03fc7699ea96cbd1d821d84cb66ccd17a3b01fe01c7147e0431699a20cc148b688b61bd4c473428b05515422db4c17b2a4116d10118d6753d85b29810c41db987198400b248fac5a85229a07c9a691f029,0xf4231a48c98e9a388c1310e858e186c18142b96d875aaa568af8452321d59a8de0c191f70c90c0323e7835576b00d4cd54b750a9e89543713816388d510ce23708fac8d7c7b004d2153d0dd18102668a60a3e8fa3111f120dc460dc014c850f49b1d4288014]) (by decide+kernel)
def stopd8_60:=stops 40 [0x2462e24bcc3119ca770019afbdf8a5fe625f0c21779248bd99c8664fe19a308cd77c09fc3786d6462b9a50af6ff218e9ec3786ce28eaf918925dd2847f7fd0c75fd27d3e80a4d7f52fe4f69dc336247d9d9ac7f2d95ed3c53b8008d247d6c6743d8008d5ae489dd1c2433af7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 532 2439 [0x44ba8acc090a5a1fe8269c978032a49e0268e209a63501952826248819a4acc1e881fe4d29371d3013a6502d18277c98102be216b277cc719edfc2582bf82c0df0ce2059bbb93d09de21b84ef1a8aa5b44b34709e8f8207febe7754277498b64ee9d51dd2c4dd09dc23e84d13b84748d1a36961310e84ed909c824d01114775c,0x16bd42790ba080184d445ba8e9aa2419e4dd90c4c69098c3cc489a007e22b9cebf02f3f4c1e89081ff13744fd10ef93726a2262c89f82ecca627fac278ca53fc3068fa07f932a4dd4b770a383fc0dc8fa42103fc99426e4b43b93c470fa33c3e882fe8b61e4f098e28fa09a922c03ad24c51302429681fe4d41d71d308164f09,0x13e4427c48b93e049ef24b27b893da6dfa93fcdea13d85d2f0c4b2f8e13d648f9bba1e84f598e1b93fcd899621b92f5c27a084f3909e635111f0f42758896102c304f511d278c93113d26a4782cddd313d0409e72aa47ea13aa4c5beb5440b0c13ce4993a8457b7ea3782cddd09e6350dcbd2a809e521aa73889fe0b]) (by decide+kernel)
def stopd8_61:=stops 40 [0xd082ce92beec23f85984eabf6ba1fd61db0011ab5ec13ba779c8fbe011a173a3f920e36186a2dfa155a33790404c009163ebe5561fc00863e11649776825504bd3f8088d7dd7c92ef6b61fc03c62731fae01bb8ddb1f6e29bb8b2b26357e4a0c21739248f3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 654 2370 [0xf877603e3f51627f891f0f27e493e075ea479bba13fa44609fb21e04fc9111f09ef3ae5e86f81fe4bc61bcdf0eac4fe10fc4fd927e08793dc75c571bcdddd509f4228e1bec07c7c589fa204fc943fc9f821e641e84f9927b49805f0032557f27dcc7c9f6387704c0380eec8fe1be2593ea49f424f996702718932e44566b0ecb,0x3d09f620be5903fc0164980df5442026a89b880efc8fe3b997b26389b8b04eb919d02d1a3887f990ec42d71f0fa91f6f8ee1088f96ea0ff2f1d4f441df10df23e478625a0f442671f0fc13fa56280484fd9280093f4437393ea49f220780b939a7003244cf1f2664a027fc82609c07786bc67aa607fd4cbe8819e113e275e386,0x249b02089903af998b7ca5edf0a0b208765051ef0e62314124c168078447d09fa24f311640aa60a0822281ca26b093364a0525011cce082818a68d8f82619c07826bc263cb3c069904aa3b5303fd04d592668c7d0e85029a83fc005931cb7f1913ee513ca46757c4817aff99931c4a0428a0339356c7cdd0261103c023f94044,0x2b0f4560b0fa60f4c4b9cc4738e62f497a587a21d88e7a587a21087668f4473304ed140bc643fc0a152643b10b5941073b4cda5fc5b2f476183c4237d48f285098a13250915cf5b3988c50892830807864a0724e6151f828408b4cd141e4d509d93509c235099126b8ea141c638506930140c7bc9ff262760887650614dff138,0xaa6096887a]) (by decide+kernel)
def stopd8_62:=stops 40 [0x3623daafdb58fe01d9d5f67b1fc6c5d950cf211a8e7241016696d21a1ed4b674b654755400911035c2cd5f1ed1fc6c42cd011a3da8004eeafb3b8b631fc2cc9dd000f255f77e7967fb6117cf2442de907b7634ec4166c12f858a1808d4de166f15fb5f1fc2cc3455f4f37f]
set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 300 2582 [0x451d147354400e865e01d094968420c21de0f2092c7d1471d8fa2b04181083d1dd352c9600e85fd103b044ba8ac960a39a3d103b3549600e84c2008b268e200ce7531554b628e6a8aa5b0c5e9844194830c344ff304b2d474292c03a982596a3a54244ff304ff2f4978106a9a380188614cc16ca6045b2d4561e9a3983d31fa6,0xaa4b302292ea6300600e84e753145500743530857c01803a125980a0116401d0d4c00e86a3a5e9843]) (by decide+kernel)
def stopd8_63:=stops 40 [0x5c18fe5c2d13fb8116fe3f8040d723757da1c2528fe46ec95f6831fc027babed023f8057fc27aadeefccecff6fa0009c55f67d1fc4113884eadf6f63fce4007be96f2002ddd1c00811a38e8b7541ed10008d2c7d7c71c3f801011a7c7edcc7f08d0bf5dedc45f103629fdb78fe3636dadf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_63:stopL8 stopd8_63:=stopg8 (stoph 391 2592 [0x28ac88b6830145450e8b5428a48b1a388b6ac307a63f4c00e850625d4b695e9a9622803a1a9b1446520d80f24811652028a0e108a263510144e4c12e801d080459a9aa4b7f440ec28988ee389530c512910ecd823338d1004591014484c511920d11f01d45a398e65b0c5b10ea60074351d20f0e8fa60400e86a642ba2803a1,0x3e981002e95aa21d88f6187d29981dc451a91d302c76051993087498b146a6388e614e384c76051a134710032144d0ec28cc81464445b8538e228c49cea60a312239d4c239c165169305161761460511fc145c511f0a293828bce026afeca2e22dd0a2d285e0a2c2ecd74247b1628b0e026afec5ba7328ac8515116]) (by decide+kernel)
def stopd8_64:=stops 40 [0x4a54b8743bb20170aaf9dd87f00214fd80bf5dda243f8088d7c8a5770b14309be73003c5af6093cde23bce63f5c0377e4a0c21b3e64fe19a3063577c09fc3786ce28eaf87faee18e9f40526bfa97f20b4ee19b3672094eefdb00b1ab8dea0ceaeee2c27d105c2bf]
set_option maxHeartbeats 0 in
theorem stopl8_64:stopL8 stopd8_64:=stopg8 (stoph 258 2524 [0x1472440515123f83d30aa5b28dc8a3983d1dd4730fa68e65f457531fa68e6a88971c570f03ca3825e985523fa38ee7e88553545536bd4c47e28e08ee5e980a37247f4fa62f441e88dbe94ea200a921e98a1e98fd307a2a91f317a20451b1553051b1a996b887d1067f427848ac7d3473140a04cc130f476a22693d1d043a6be,0xa392051a9302c76051e931fa6154c51e128ec8fa14626a60e62a98a3a2acb47d0a38353]) (by decide+kernel)
def stopd8_65:=stops 40 [0xfbe0104234409d7086ce0e03e512a43f806ba13ade43e56302f50d4d06f53e8058d7c2f5c27f9c8fba013920848881ae8d129204ea7d00d74275bc99fb7d33d58d742f50d4d06f4be800cb6be67ebf99eac4be17a7f865b847d0e35002d60fdf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_65:stopL8 stopd8_65:=stopg8 (stoph 451 2619 [0xc735429188148a43d0a3f207b343020c52314522115cdc9651f1b7045229291098f66879443d308961b814864400bc6381e598e22ff81480754290cc70a4231c45ff8e147e430ceb1486514824573715b947c43eec70a4221482445ff1f43d9a01e51314806a21147e40a3e24b11ecd6621d0f824eea3983d114c10eca5e98,0x72089130ae7304488fa2103b85e3e97fd98ed4961fd7fc408d18e022859d45811223b11492419a971c0f3088e652010f4d7337a1ecd0f9f0d29208841e8ccbfe1e86e225a370f40f30d4400bc4b71052010d51081033bff2e8d2c473978a472814ba5ce588e63e98a473aa5b1d0c1e8aea611cc3d1587a60291880796445ff29,0x1aff94984006488c8c52810a4f2527122a6cfad1006ac458220b8a484c811b208b1bfe90eca4d38198bb74195ce608b18e2a4d06cda3c2d2a84243b19814985276a456d0a4b31c6705852510df4730e8811]) (by decide+kernel)
def stopd8_66:=stops 40 [0xff47ac7f0045db115f7691fc01f6abe90a7f3bd37bfd2c91fc0276abed227f7fa58e3f801bd57d25c7f1bd10b7dc68ff391f740272410911035d0355056d032344a4813a86ce81f28952894e971686ee86e297127eb89cdf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_66:stopL8 stopd8_66:=stopg8 (stoph 461 1961 [0x331299496ca6425319b7cc89653112f37a887411721e86e2a8866178fa5ff664bc900fdff108c09986aa6416802344298494c04a57252f90dd052f174a5d2120a4a5c208b9296c94b44452c9066a594b044052b966a5d4452b125d40f94aa514a86a64529915be207e825e8961b94a44c5289261beb822d940dea23199e2ffcb,0xa6a594e06a2252088094734d4b114de4a6d35113fc160b053790dcc4ff0251894dc4160a6d21b98b60b8030905ad510e82bc232333c5ff972d14d463853394aff94d84a6b252a9294881ab189da50ad046ccb1014b442960db94ae53d0dca6a21b94c64b6229a48e94a84a68207d061f437a8cd0613349e8e9fa1b94ce55ffc5,0x302322ffb352e388c5ff66a58aa4b0481d8cc44b8e240ec76229e0d48f29dc98a76253a15cf14f04b6044514b1292714ee702102094b2888934d4bc53b1c08550a752cd4b29d0d444a5110129259a975114e64c629c894e051cf14e6446251c8629c8e042a85389]) (by decide+kernel)
def stopd8_67:=stops 40 [0x72410b7b40f34b9900f32014b970fe01b35f09b4fed840799f0c2cde8a67f69917db278a37880b0b2c63b4a22ca1ca900b9557ce543f8010c7c22cf75825e8b861fc0066bef7e297f9897c3086deb93d86f0dadfe431d0b651d85627b0c17a9726017b722971e017a1f2ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_67:stopL8 stopd8_67:=stopg8 (stoph 496 2681 [0x60dcc4ff075182c079a420c30c1030f450c7d12c8c88f81d8c3150943d733328ae07233777140034f4c81d4407a8f8fa1c8c3144818ae4c0e466ee963987d12c8c88f81c8c314c230c572607233774a947f13fc7d111f978770df07a17e0f4d70a163888fa0550a187751014c3e8de30a095ff4805e26a8aa5ff017101f4fa16,0x2188423014421f4414f3c0b515884234723cd75a3029d2cbd0bea20544c7116c3e18287be1ee87a2b8e36ada850f47d1c70b87d11bb7a88433067d1bf8ce63b02e7f52d8240eca01e993275cf08c500f488ec442323ca64eb9e3988c500f44a064ff09c9a20f408178c8f9a8dc463d8f089fe1e86e313b80f3c87a398c3d1d46,0xc1e8af1be19e5106f5118cb5e68c0e41743beaa6beaf3ea210246037f3e39a998cf057abcfd298fe3b11429a9667806]) (by decide+kernel)
def stopd8_68:=stops 40 [0x5deafbb587f002187b4dadefce1164d86cd6fba71fc26d1fb611d8f97dd28fe5dec15fba31fe720057f92082735bee845cf8fe00d255fb9d070a3fdcda1f2a6f0019a7bd78a6c80c13685c9bc05269fa909ecb7806cd7c26cbf882cf6de95a7fb64ab44e47df001e6ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_68:stopL8 stopd8_68:=stopg8 (stoph 397 1544 [0x9f3523c372538982a78d445b0598a11f0a2922268a9d27302a748129a4fd0a9c254d98e152c4467980a9c25e854d10a982233ea602a6caa8ae3854c90a972233cd50a9a2153243d0a962233ea6037ca98254b9a92ca9634d5446a78cf968a9439648c64003a42a54a1cd89417d9f9530074bbafc12f8dfcf077ea55084876530,0x154a73795546a20aa931f4e33682c447d45663d8de08171c566044b35d60f48f0586eb17a6a8aa0b10538e22d8530f4c055411f4c1e980aa821e983d35445b03734723e2005931c2a9c987d15855391129e417a3515b330fa21bc0dcaa02054f1400b26382cc50aa622c4154a7154842a8cc7a06655112a84ab23368b2a8088a,0x2597a3b4f476055792ab8855590aa8250c1408455692ab0953655f6854a12a44c7839b9184c872b632695566a]) (by decide+kernel)
def stopd8_69:=stops 40 [0x3529fa44de977a3f8027957d1e47f6044f2c9000fd55f49917763f8020b57eee41c38ff390013dabf76e2ed47f27bf09be720020757eecc5d88ff75e896a89668ed641013006c58fafa5a8bad1fde7c004da7f7560136d3e975204025fdb04da9f007deafa43869d7f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_69:stopL8 stopd8_69:=stopg8 (stoph 364 2384 [0x7a63855e130dfcab623b2aec9558707a1be54a9d4caba255c9a8ec3d11cc4055c1347108cfa6a5d46f0454f1422adc956c4ab42156463c861b9e34149887b26a0b0cb1984da8eea202ad498ab4350a9a215664102cf3544679564638805d587307a47815384a92351d88ab13539880ab0262ac492c461b4c018156047d0b4d4b,0x2f4167e895e7d4a67b04210ec16a986308765621054c1dfb82c99b821bc44d0ed53c5619a9ccbd1d95864161b880a561104ae394cf6202b0498bd1595824450620c71982b16a8b545845b037597d2988c4b82c3d1587a2b1d8156244056013155e6a63992c4055f931cc6f2ab888c55f12aec84b2f4771c2adc955a6a748ea15,0x2991e54e9]) (by decide+kernel)
def stopd8_70:=stops 40 [0xbbc203353a6f38945c75dc307face7123f918a44e77a2979e979a418f7968fa2aec0836080b0b52623ca5e4a1df900bc757cefc5e28bc30fe1eea00c291f5fbc10cc9817f30ba49bde7c06a4feefc7fec9f87ba3046a344b73ff5344fda26f449bd4ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_70:stopL8 stopd8_70:=stopg8 (stoph 548 2387 [0x891ed8361b6e7ad15188a4e43da3505959c4acd21be88cc669f0d54c54d17a3b2b24dbe0bd7372b38c710ce388553159a4c3b4f447b83382c46f82b30b395ff5f235bf92b0afe0b11be0acb281615944aa02b248623cca1c6eb47bc64b535b3d0564167775f82159b9bf9e5639c6e57e27a8ac48c158c5182b14896788171c2e,0x6205a378acf237f315a84fd102c43bef16639c571d95ae4e6a1a697c30de731015ac4c2ce62315aa4ad420a9a2b0c97a3b3988c5699315a9e8ac16a84e388ace2aa6a9ee8168c159a443b347102c42d6aa5b101b8fa1331546f99e1e94cc55278efaa68bd0bea37815a44ad1256612b2cc70a9d251b1277c95a04acf256392b1,0x60f60b2f1546f2b7ceb8b4703dd2330c2315bc708962ecdbe4344f0f70e0add31e56e139c2b6c95b44bc6fb61e8cc03db3a396e0cb18e22587c313fd54765e1f4d1c43a3b8532da6da8966108ad9218966ed1be4b4771dc088f14f486a88b7e388ad22aa611ee8168c15a2443b347102c42d6778ea15b040ad02081618102a]) (by decide+kernel)
def stopd8_71:=stops 40 [0x47e223014d57c5dc7f888c15f0cbf8759bf2152f69963fb20eb448448d083224c84b50013bd5f6ab0d523f8035557ef64feff4b2c7f00edaafdeb8fe786b79e0a5eaa5e9b24fe012223022f57d98402150bf5927f742997cc59e19231e065de0feb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_71:stopL8 stopd8_71:=stopg8 (stoph 495 2778 [0x3b0e2efe0aa3b15441eeadc44ba8876a9a1dd42b98c7098ec3d1876ace8ec3d1d83aa43d03ea88761fadec01048210813fa3b54cae52021158115c86fc67d353b9907bc4171f8010895c65057112b84a0585d7c15c64415c0440b2ebe0ae23911f01615be7148ff3ec5e8b18770bf7b05c7f11f2b84a07f95c043d302c3cbaf8,0xa23d887604cc8be1e576143109c0e6110ec43b531ec743d11ec43b10034110ec4731549600f59044c07a8d444c07a48732bac8de2315d440aeb223308d02ba88efc71846d352ea62ba495ce573d512cc33715d27021542ba0b352cae735130ad1030cd66a58801d0d4c200743530fa229d476be98133551d82154553183f108c,0x182615ea65ac0ec0fdceb46253aa47cb44c2bcc889615e86384c965791115e65080af224e5809c4407e078cfcf379f68c4440413ce804e215e265a03d9d22bf74af02a5ae81a5f43b111e57792bb88ec7504d0ec2bb482307]) (by decide+kernel)
def stopd8_72:=stops 40 [0x1a1064504b50ba7023f802d16bed5a4899151a0b453ff448c97c02a63a5001ad871a0356230d2cdf64272bddef8bdd012b5fc44d020d2fb00b163e7bb7cc34f23560e9b5b0a360b1b05322e357ef6c02ad3f800cd7defc52ff30df64b97b2cd0641e2ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_72:stopL8 stopd8_72:=stopg8 (stoph 642 2796 [0x7c08b9dd84d6a96f53057c910ecc3783397a15ee43c5743ba882f8b2bd8a1898e07bc95f8442b95f64010882d057d1a61c9e1d07b8878b2be488765e8cf842b81e54210ed061f4415f053c038801e4d4760b1bd020e4f007bb2bdcd440ff262a82d0324da780ff662783d1d82f28e203d3c01eecaf623b8ae5c203882621dd3,0xa6057d53c0f990592ea161250844b44d0ec361a3bc00f275c2c20960e4b063535caf4252c14d42c10a05bda326d2c0c8b2c08f5ad189c8a5240f80901a07c8bb2c0496006385320c9fa8de4c07c4bba857f9035da6b95fc4afd23b02bfc813154a750afe23e88767bd4c202bf4fbd44643a6b4eea21da00793ae4b0f4c1e8b54,0xc8dfe5f043b10aa2c8b0c2242f913f87124ff12f35544210aa22dcf70b0d2210586104dc225913fc71083bf6f8e03ee6380fb18e15ea4e71d92c023486c64004b9c17aeb5a3149d2c07d4bba9896012e6a210ed1343b15496202c2c88771f4263b1d54d0ec2c2c9ec755347b147e40b1534585130fa68e6007d08b9dd84d62de,0x2c44a9612d365d68aa16206a03d64bfdbbf0194d496db4ea201ea3ffc16b82412e34d71161e6dd3f3607a4ad7460b0e214c4ffffbfa5310ed08c22c349cc]) (by decide+kernel)
def stopd8_73:=stops 40 [0xc447f008f865fe41bfa1acd2f9c0574bf80d088f8f8608fe006455f30f17ca3f8057c3096aeec8e1c4444e9fc0174abf7c63f974bc4ee015fe481aa9d91e206469811a137415d44bb4be1447b42b942bb46af2fe03035f1374ff82135f2bb44ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_73:stopL8 stopd8_73:=stopg8 (stoph 718 2830 [0x2c68effeef858c9099aa17e1e85f4f5e2fc1dfd75bc76dba1162c5bf09a0976e93f0a616305058b94058b14162a5536fc3546fc0b1434e588d713f3c86d44dfd3aa1058995ac302c99e02c4cb7eb20b6e530421d88b11200ca4553bf8e61d8711620446483bf0065286fcbd116244968c05feb13f768762104f0d109fd42aa78,0xf44592913f0770b24200ca4b232591131642477044b2c808218ac858e9176c5b8b1f217cb1e27ffd7a6834710816c211cf5e425505cb1d20900ca50d9b43df8d178adf29a315105f5e53fb64d1ff8aa0b4fe4848b1c22e3bad77e032957d37c66a0065286c9a1cb1a262c5c82e7ff592d4f5a30d9344032946305f2fdbf2c6ce,0x9a2ca8982cb0965641fe1e4b36b9b93bb6a1bd4cd8342ca882ed7b41f8266c1accc6114c3e13c37226800c592162996e3e983d307a60f477d0954c59212ca49650411af96df6dd21a33f88df25a3171a82fac0652843b1058d91699d058c1572feeff7faa9854d37a1787a22c9c92c3d2987a22c9889fa433154576fe3831612,0x4b372059b10f4420b352184ce60b34294e8defcbcb332863739b2698967309d9a59913bf0f44840cb3126313f8710844fe5981006521e81d05a93ab4bf4bbf8e1622483044c0194cb0bcaffe137c368c6a70b803299620bd57f4165e5d2fa96732cb8c72b0682d530b2e21b9840b6b9b3b34b2d20958fa2b07f96584c0bac5a9,0x16764c59a9a82d531ae6ce6d27874b1e25f5116704bd23c0b3a259c9154777cb74569e134639216644b30229510f849670]) (by decide+kernel)
def stopd8_74:=stops 40 [0x119bc4ee79e6fb4bf34fe4669f29ddfbca849a3aea0fa43ad3fbef9d8a5f8a5f7b440613b4bed1fcfa44ed1f43346075a1f0a0c6a119afeedf013e8b5a0f3a22ab447f00edaa4bea0035b08157c4e512f6c920884ad2fac02ad125f487f0019afbdf8a5fe62beb97b0f144ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_74:stopL8 stopd8_74:=stopg8 (stoph 552 2846 [0xbd0b3d2957cd2fe2cf0e18e89670441676554c0b0b2c2aa16487168440108a9f9a5a09a61c99680457d702c8c94cbc5967e443b0f4670f4173059f14f2cdcd4c07966a4395405911c3b27516b19c3e3166c45705a1bcb2b3af1c2c8494dd967a54705f376d9fda59a115c9816404a65e59e11dc3c40710ecc82cccabd428532f,0xbcc821d88499c5f589fde1e993e0858c7b42c60920848e5730c4fe5a398e60407cdec05a313d9aa63f4c6cf621dd789ac26f4417d4f65a29049fd3dac059d12ca4d445a21006823b116726a012e4b283531df8ed4f4da68c593927b6a163dea62d0c84f8d420b2620b13d8572de39827d68fa164a44ee16e3e982cfc887621bc,0x8b4725e88e660b4d2169c47d3d96cb4d282f1fea7b1f4447cc60421fc2fa9ecbd320bd1ecd5308762126717d64ffdf2f53985fc5607c57c734f9b1d89fefcf6f3671dd44f347109f11ecc3bd62e60810179927f4f6b05a610b4b21e85a518e16926a22d862f4aa0775120b463cc01b89de1e9933831e1c17a12d209ed6bac180,0x1aa2a9]) (by decide+kernel)
def stopd8_75:=stops 40 [0x186897fe2ff41a051a5fd8bf900ab5fde0614cfd3f53f8616563efbdfc34c6bef032453c0cd171f7b70313aa38d8305ba9a078a03075a343e697ee1d68683e68e347714fe18635777fadfeffa34e7fb4bf54fa31a9f6bbbdf3cf7f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_75:stopL8 stopd8_75:=stopg8 (stoph 698 2894 [0xa5f2831f90aaa609a4001e0194a12a98b1c44ff9cb4671d448ea0463d20beb019493f99185e67d90037174bfbbf9fcd90ecbfa8aa77e8cb21da0c89fcbf1c40b6108e7ae38a999eaea210246037f3cb50b1cd743bb084645ff6658e23045a4bfecea23987ea203e1241a980f882482123930ae73091c88e750a00e86a3a1e94c,0x3c43b8e6bf7ca907a610d0370c67c0cef0f35c308c12e90a143d2c34184a3f8268d0c0f59542519b9aa47f06b97c6231df78a278e1330cc47cd712a88bf084627f94c14287a141028fa154c138e61d8902d1947cc906b97c51df71f289c3d314f61e96b9801b89debdc75b17a3022f20c5ea8c477d44211ef1410ec3d114abd,0xa61e8874261260bd64211ef5822d9844b2d4c3e813010f447ba984e9f40b47e0c215c551625181fee345e813ab830f1e81785c4178d065ae8c6978e07c643918ae04be4388661a307a206c18ae1f419b830386b860a8f7c4211eea60a0a186868323dfdef94108354aa03c76a38b5c359a5ea2106a315c0978f7c739e3984632,0xa23df173d446fb1a3da1186f8e2a85e09f0f4a621d0]) (by decide+kernel)
def stopd8_76:=stops 40 [0x181e01575130347f149fcc57d72f61e351302c7f888c08b55fc091fc30feaee72e6f1c51fce5cefa838a980e3f9fcbc4ef1103dd1823c40d991a15f41874c054c0343b543d341a92ccd6a86c3535187c683fa87f3993fb0d9bf530053f9868ef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_76:stopL8 stopd8_76:=stopg8 (stoph 595 610 [0x542de896f24962a884731d60d42de085bb9116ec4aff02420b76257e8cf2dd4eb96e24b70260b742085511cea16de4c16e64075431c55f8b1fa6d70c0906796e44316e242dc0f3304cc16de415ce75fbfa625d6962dcd3eb9d5c383a99e617f1581f15c7627cb39d4407e3893f8d305b712d9882caef222db4a229c85e9f1594,0x3503cb8125c012dfc95f9afa0b6b3ae744cefe5bb03cc3ae11d588c864bf9fcb505b6a3381e21d76a58208a821e3ad91908905b659b3bd5f81ece5be92de0e7f2e0b6d785e0b4bc22df88eb4464129d89062ddcd4975f85752e399e082bf09a41e89007867ebc7075923aa9116f84afc264b5cc3082df4a0b7c22a85bd94abf3,0x93c3a5bf92f44d0ec44b0b8b2089689a1d8fa2b2e28847c129753548f037c412da885eba2096d303e421e8133920f6b331fa1302dc88ac316e24b70283f913c95c03e3e94cd530115470ef57eba6f42f6f4d5119e5c49022a4eb971042e1c8731da2df88b22bff72e18d4191497a22e149cc319e5c21422e0c8252cb82350644,0x54a663f42e14824af0fa60b8c247d444cb5a2875171475c0b8422b978fa7be4c0b8322b97c7ea63d9302e088ae5f511810785bf90bc347102c8f]) (by decide+kernel)
def stopd8_77:=stops 40 [0x3baa05ba19ba166a1eaa08ea7b0019ad8dda3dd8a5ec5952625b10bac305bb7b9c8fbe01723ba833707aa1fc0066be3768f7e297f16549897c3085deb9227b9c8fbe017fe48203c5305cdf82a3f867735bf04c6088fe60efa8146ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_77:stopL8 stopd8_77:=stopg8 (stoph 712 2951 [0x2e451f11aeb172a4111f361780bc8fe2e58972a7033e8e0bb28c1689618b94220f23f50b93217ba47883e720b0c2cb8d25c912e4497204b8f261d91e01f31d1c7753631649b4b8e25e4eb4423276aa23bf02c8f0c5c69a8ee47868fe774bd15e8e23dd4266154467d352ea3311ef54b79a22e2c82c9814560938ea27817b807c,0x4572f323071174846726205817464a6ecba235117424c1eefb171f2e6885d01c17307bcb972219c2e7c973c4b962205a23e18670b9d22e2058791fc0855058ec7f173849e58572e6c950d30817c647978b742e6885cc141e9813c6b0ae2d7a8be3c1fb47c1783288c1fe63308cbc74b9922f17306a2531952d30aec630f16e97,0x5847f8e976045975e5013572eac952d16e975c451f02eb4a173fcb9521791fd1f2e6c85d612eac8fa328c3d6c65d5135f2308c200fe8983e721f1f1785e32417524ba825d392e98a05d214d15f610ce3bc00b25d269a3e8c61181314a03f9282e8887ab87cc7bea299182c926a101e7b8e210aa210ed2a9ae391f3d93a8e974a,0x84562246db6d2f04805392605e012997977e49d4c0ff05e120afe256d303fd977c6385de915c9fb2ef0822eecf78677480bc1d2ee888bb92623e816805209edd2f51f2ec497704bb725d792ed8975c4c5da945da10f2ecccff2e5882c8fe0163b1fc5d91179047f04d5cb9b254345ba176242ebcea880b9b20791f05e46bab97,0x47ea63d9302f148ae5e138e22f109947f2160e6337464835cb9786477d97]) (by decide+kernel)
def stopd8_78:=stops 40 [0x31a7a6f9c8fb6017be48216bec8c108157b7f94cbd98aa790019ad8dda3dd8a5ec5952625b10dac8157d864cde402bfc904245bc814feff5307f0019af8dda3df8a5fe615f1091b79029fe19327d9c8fb6013b2305cfb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_78:stopL8 stopd8_78:=stopg8 (stoph 716 3014 [0xd0c81d4407a8f8fa48618a418bdc6f834c818ae4ea48617ba50a14bd2346810f736388c88f8386182858e223e81548b186285c9cc9f189702379da82e28787dc53ebbab252e1e4e38f8b16142a74f08b54a6c7d3c87b030f458043a8af6fa4092862e034203cf7dfcf89995c5e30d0a1b1b4a62d613a86f8bee2bd41fe0bd737,0x1f96a307fa41753fc10d83473cfd34a61fe127f841b8650f440fd34770fecd49fe106e1989fe6a1da153a321103342859617e0cecb454f1cd3f34c6161393eb4b82f4ecb0830c31038e4c8d061f0682591911f090c30f8b47d28313b8a903d7c2b94fe682c7c1a183c866d48fa92185eee28006904197a6b87b8c221a08163e0,0xe0bd544e92c3054eaa3b2c5cff30c2881950311928fed8c508b683c8422126d86ea53ff17240c27fe48431ab97a40d170936c374282180b30cd527f8eb0680f0aa6d450936c3c2c0612165e29062d250d5c3e116d06e9453fca8018494581433462839ae1e0a143d0a26a05532c78a172725a7408b8a1e54e16e3809baee9803,0x10845ba98489ff2f4b10d07a150440dd3fc08370f43c00309106cad3762d0caa53510b72030e03e0d13fcc500612018b0ee82216e9fe061c07c1e286a9aa00c24166e6046aada153a321142cb0bf1b454d963a153b3a05ea2692c2f2bfe4e542d2]) (by decide+kernel)
def stopd8_79:=stops 40 [0x614a7c027eabeefcb4cfefecf5cfed863d8dda3cf8a165411086498172434715f30a7e0ca166a244a0098af9c1fc6ed1e7c54c41c4be01878a65f30434f4bf5bc2fce70c2e29bc527f30af88eca5e00335f7bf14bfcc608be01e2cf0c32aef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_79:stopL8 stopd8_79:=stopg8 (stoph 661 3095 [0x849168f4c464c22631c201100d11e041861bba08e0c617c4addef9638618823831bb85f12b7142c725c6f23cb8a64763d91eb88c8401237db0c7e81e61928880063988f35437c08981be311e0a19837c2188f7c43787a7ba3081614e30c14fd004220bd73716511efad8f7106e8d5102c354f7c17ae6e7e801a23f051548fa98,0xb476a3ba6a39ef82c01e4a57c296c74c7be5102d135728816ee98b59fa2318673df059ec1135705944eca62d62c77dfc218bdefe09ab955068b7400c42354f7c0ce685e6db6a0bdef94400a84a4e3115847463205a130d287941719b7153a75619401e4d861538513a7b0d0c6ca3851c10d394644b63da06bd0d899b1d3538d9,0x2c2a0150e3df28de210438c0946956d1490dd1cf7c5bb89cb87880a7df162ca9c4ebdf6f9b2c34a3b131ce1010a0f420c421184c198f7cc5044d5c16513b29eb2e3dc278d56a6edc06e7be5a2d17bf3699788064764ea2d633871da28ae21bc1687b45ae9c75d8268da8ec6f05a006721c9807bb0dedb4f1357ef8e3b1bc17f7,0x4e7a32a1188f2850f2cb8f6c64e34b3682e506e3f420d54f7dda39861a0628662a026ae516e8505d4f7cd70e26a3de2e026afec5ba5337a7b0f1d965a8e8e8b005428015088d757280844749c62ea00a84d70df6e3b5a00188f7c171cc]) (by decide+kernel)
def stopd8_80:=stops 40 [0x3d31531432430204c003163ebe15a3fc65dd52040900062c7dff07cbefedde4ff83a7b71ddd3f2ad479f389f845a6e4ca89629836816e823e895e9fce479f00293f7771fcab51f7ce10a26544b101416e823e1fce19f0c282dcfbf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_80:stopL8 stopd8_80:=stopg8 (stoph 872 3156 [0xd500542130fc6eb0c104623df05e165a9ef94d869f6d40ca0d38770db90118c5510816aa7be867a9816840503ac1e502a7a2211a9088f81431ec742bb44bc733de4e9d07a47e38ae85cbcc605a7cc236da6b0b4ea1a2031742bb52d1ec37be28651cc622d38fa465234ba6850f282e566ed0d04688fd4e71972d1079ecd286be,0x8254d2a1d2ad74079a5c2f103ca757102c871366d35f5aeab7c36881c5382ca17e51c41dd3694fc16ecad1d0bc40b390645e38fc4e5c3c4093063162dbc831a38ca1538513a7a0cf0dcb6c7bd2da0da9c4c83840828c460084442c28c691442be23c4a5a2d6f6856717a6a15f078f44d0b476ad415043290f840731c167be7b0,0x3c41239e3161e850abdff0d3a7c0ca469d3b56d1ea68b831b533538994708224102ccbac67be096328a5b7322d15c13e641a1c042289a168f59a273d668703f08205156004228435790de36c7ba9ea2b934b1a7e375c138e9784c2f781a9c44782d286e05943ea178b274fd44840947cb8c215d9a6bb6d4503d8268751e540b2,0xa9f05105080138446fa9a2a802a11014cda30cf188015087a1bd4d743b9bc753447500193531ecd688b50c9c4413220aaa6098aa170da333c62354359b1c416a2671cd90712119dc019277b3832694f28ed5beb07be2dd8e47c5ba090b5c8f879858ecffa8ee88f0904d5d416c78b747d34462ca07e0054220c8cc60211c4e5c,0xba5c7aa34e4a363890f6a30d06cf3ad266e1948882e53d4c0b1542e8f1a101428120da88458e106214dc2b95487ac3d206832891058c48f1463b291cd8e3395086a20d03cc3b445b53081b3897d1f6a1940e105090e30a2235a20f4391b1c2c70b1cd4dbfc18c2e4ef116d0a82e4e483446f3577f3d4ed19c64f2534f51d82c,0x9b1887604c343d1136ac5232fa4a9a2e3299611a143ea6058555]) (by decide+kernel)
def stopd8_81:=stops 40 [0x173c7f009a6afbbe8fe00b8d5f6cb186a0e647f9c800d355fc33186230bc7f006f9a78adadf85a7f77b2fe158feef6f11391f7c0055a6148c270d923fe12abf846f17f5cb0018428e0046c182b58d828d8e35fe8d3dfaf19af8779d7001820cfdf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_81:stopL8 stopd8_81:=stopg8 (stoph 520 3022 [0x32cc99824581061065710330089d92e2d6bdf3144a0c322908c293505861890670cb821e6581301088cc6bbccbf2ca34e7b7003c931d0a006223e82ccaa26195486399314098864c31218504054263519952447be197c7063910c422184e43d301447be8550cbd21918e248fa861310f4c18e051ef861298e23dd1840b420a18,0xf1fa5be101f8f4d1c161ef932981f841922cd5118964f7ccc8266390cc62630b8e4839e5c106080a841690198a70b30b4885732ac98015082c406621300a84c5326161301498bc6be30739a0b3df30c888320c5221864430aca107a188c485a3df42a98437802a10c2a219864cc2260171c400c44c06219310898c7be83065c9,0xe083e4a61aa0b041aa22da0c02ea3b1199e43d00622667130667942c1dd62f4770cce22991a20f18e53077a98fd317a63f47730fa6a866693330a23e398b622599986a6419985549752cbd25e8e6041d28b76e205e0588ccb220e11d888f332886147318686d2d59276215b87a6045e8af0230ee38ee2578332881992454c40a,8]) (by decide+kernel)
def stopd8_82:=stops 40 [0xc06bb03e4f0046aafe248c471fc2c50c11aa6f003a6afb2586d51fc2c50c0e9a6f00146afe2286d30fe01835f0b14301468de0058dafb68b04fe16286058d37b04c14c4318821fe3303bdab9678c77d46cf477f20187e97c3bde2eeefe3fbcf801954ff0f461d8c390fe00655e1f1fc377f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_82:stopL8 stopd8_82:=stopg8 (stoph 465 3095 [0x43bef8e7b87c3471d3daa88cf66a5819b040cd322a866c937c0150860cd221e866c18e2195c96e18cd126335c8ec119964e618162a91e83470cd7261bcc6335899aa51cf0b39d4c02ea3b1199e4018899a84c183d39d4c1e8de06699334880184787a19a2702101a82ea3bac9e8ee68e23da8fa0599a04c3e98bd111e50c3e98,0xa8a778550592f90ae06709b704243ee00d447705d99ec03e67090338082e3accf61f2f4337c99bc50ec107b860337cf3d50d10a087a5b8a9e337899196d52dd79a2139a88b6cc298aa3ba9ee19ba441ff43b308771c3370fbc7300cba4aa336c96e2131c66e9119b84b632d10469a63368d54dd7db4c4252aea19b64cda20b9c,0xa9ef82c99b8eea9e05d4c2121077102a68ce3268e133dc729d4461a08b614c007422ec1ab19c44007422d75ab54ed0ce223e953b69a970034a75116e016c729c71dc0064a41e883d10be40351076a9a302e296110a4eb01]) (by decide+kernel)
def stopd8_83:=stops 40 [0x11981de01abaa4081478126056697c013e2262aeafe268c4b0fe0180899f1fb86f30102de3f88987ba2f8060d3c44c2c5378053c9351ebd0206aa0d1a151a25ca0a5ade00c2beefd002a302961fc034f24d63ebd036f98c1a788996f0061afbdfa060ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_83:stopL8 stopd8_83:=stopg8 (stoph 696 3300 [0xb1ed6a028bfb0fb5446fb7a68822ec89f6f2d0e2fdfc216129305c10bd947109fa782ff651dc14725d3e8dbbb6a0b1d11ed5886620c01888de3b29d07618223c0dc1614171002110f7d737c5a88761cf7318f7c018886e0efdcf7c6f266e5045b0a60866551bc354f747be26782afa0084417ae6e16a3ba17b8211ef82c46f8,0x5040b0230088a20f2d8de9c2ab0a23320d05bf2dca382e93e45f9260ac42f25e5c04e5f5bf2d4510510b0a6578a9d01fa7df4682fc1b4445e9a65b1bc42179564061efc7058b000c9d848b03b59ec3016de4c2b38434176ac3016df842e25105427c5a15171ae45e10a8a2c0422acbc42d214175006223be4b033a5b5fdf605a,0x446f46288b65305d8603115ef86d35da74de1624698ac6806221510d25d958c5998c75d232e114b4821a9829a2c4619a6843420b0188850062200845050a8821b8189f5c8c222cac69d59788664288062219cd2eaa32b7cf7c5eb654de556900c444ccb41700b6a17a71986e4806239720d4460917c1a73906875608644bd158,0x10c143a8ed1cc0831838e386963413421d131470d2c62398ee3b0f4f7c9d3a84ea53c849ea21dc10ed0872700f843d3df15310aa2b96ea28fc8162a68a6a88e614c0036318fa7b8a390735601888b2310d30438289a4f4f63e821b9006a2ccc23d87ea21f457b600753df1db88c37c400c]) (by decide+kernel)
def stopd8_84:=stops 40 [0x18de3f89cb6ea34fde6822728e09c9eca7f3410d55bf1b4fe8b65fc6b18d23fa2da5f3e711d8f97e338c653fbc297f18c7f785ecafe308c5f1ff174dfed8b68ff1981de1eeb5c0158a3f8b2315c1818fe013555f6db18aa314c7f0055eafe2886d91fc0153abf89e1b5c7f00f06df]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_84:stopL8 stopd8_84:=stopg8 (stoph 409 2422 [0x130fa6007421a5d64aea597a4bc1aa00ee6a738ed99ec03f1c01989999ec3f513300fe7f4c22dd4468f939c733ba91f6cd1f3509c710ef021e9116ea6a88b6cc34730ac74c1ccd1e208301a3c445b418bd302552dab0c03fea205808784d1d26045bf530061a3a7073a0f605669d302a98d1c221d91180334708fa159a965e98,0x36a68bd1d87b348898400b248fac02c9048179002c9a60bd988f88f669091587a28f895e0053221dc39d58e87b4029940032477ac569d3470d223af86909567b1d042b0c3e8acc2c8c17ba5ff9617e754b0587be4ca617e1108e0c05e47cc085ec095e9e0bfdd4a63a23de044c0df0021116a84c760690]) (by decide+kernel)
def stopd8_85:=stops 40 [0x7a62a6286486080b020584da60020b1f0fbc4a645a1cda2ec85faeef120e6c7f1ff55f224822cf35771ff2f9e68c8708e23214320c84bd30d1ffa0069ea8a2040abe4ae1e1c64085d718fe31f463d8c7918ee31d46398c71013988ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_85:stopL8 stopd8_85:=stopg8 (stoph 486 2827 [0x29597be7bbb6f74408748f881ff5102fd8e88c6be7b0f4c65d6346892659eef86bea5d47711ef5440b3f08cf1084f060c9a4870ef0de4782eb5bac111081a4654b86398ec3d099ec2f307a2ba9a38844331c45b0f86a88991f0f30b1d0f4a67b55119f4d4b040b2783d2987a00d4447b0a63e98347116d586a85046103b8aa2b,0x158a034e8a34e4e307c869c134dc8afc620ad117837754d1a2c9844e2834d89a6a6bc680864d3421a664d3232e2a390d3126981044b21ea60b66979a983d044a2330c08b6697141a5a51a584d2b227889275445b347108906388b61f0c25834a8fbe8d293ee6941c31b7bb5113fc3d0d2722770919628d0ff16069a4c63e3a69,0xa71035349802349a984c2337634e9da3471c228123cd4b26a5103524988fbb181a904c2226a2931a8e4d37376b4ea1a3469044f200d04d4626109351491e6a2125a08c48236ee69d4b468c28c2259350c803690bd198012481a8448f8e5a6a093500869f930048134f8984042ef68af1691e69e925c01249a7848f8e2c1a7640,0x18484d38375b4e99a3479c06a7923cb2e26]) (by decide+kernel)
def stopd8_86:=stops 40 [0x871fc55e32777fd0873fc00c7afa8be001e353f877841a77b8b78b79000c146822511757ff4a93d80089470006da7f51213daa450202878b5fdfec314ff007b6bd9ce8fe2021029f7a24640ef4548a17f26d2c9f47e53817fe8c3c55d91981de6002020cf9f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_86:stopL8 stopd8_86:=stopg8 (stoph 723 1105 [0x6b010d5f2615148d5e2557111aba481a26ae1356c9a86434ecc783b311a48829812d4433d4e73df23cd5a25b34789ab2437fad030a0984e4d3a24111101ab04f7cd5726ab10d55388f30a8d43098a55347001928c184a52be1aa84d5326771f7cd5228d4c26a312f435448ba281ca0d3e2ce8d3931f90427df0d502cc151cac5,0xb44ec4215c660ece79e3e369ecd642ed6a66f5a2f447c6d11ecd6426406f987a3b42d2c473a8876a2a9eea241ac279808646fe243b0a793f021021d88f31b506fc36eb98627f1d8fa22df0fa6d608d1c764ffb6b358cf79e934d83d154c20358898d51deb301ac247660f78e25f4420f477531ed3707a20f4c61084210ec42d6,0x21a774d15401108630647b00443b1e437581acc4d653dd3527a6aa1544239eb0efdbaa605c9a0c3e88013085e57f1da48ed046933ac477ed25a0bebf8aa3a6d4b969e98e713d5442a88473ef1f43594d4421da0553197ba80221db59ac47bd0aa21dc716046b193d268846b21efd1c4be88551d88660b0b08323e3689e5311f1,0x61fa86b512d880d6c21ad66dc6fc23e8478902320837e12a8424731985b11cc3d1da61e884239980d6a21ad247d307a22d9ad243d1d82c3d137a27621215d33041e88d6624b0f4420f4761e4351a46411a3640019264f10b443dd34100221208c8ce3b591da88d2a5003243daf21bdd3441ad045a6741ace5dd683d884739ecf,0x2388c22a93d76b3a88f]) (by decide+kernel)
def stopd8_87:=stops 40 [0x325d0c5d32550e75176d1b85324d3245323c80646a038d1d7400c751981de0181069e9001531b286be4dab74b04cb1f74236598f0b088b1d0fc9663c2dc18d8724efbf740160813ebef221c002e68f1e7f0877d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_87:stopL8 stopd8_87:=stopg8 (stoph 850 3437 [0x21dfc8ef046973acd82681007488b040154ee627b90a9d8aa0baf671545737ce3b008a3ac04420a1465c61d86b0a02a919ca6c320154a1d8040104531af02dcc024c88de6a60080208765e850673600aa477ac087623b108e7511887529da1187d120f71c6ff4c47b56002198e003a5237c6ff4c04323e8907bc2119003d9665,0x665505b7fc23811478c437f8d18ec668cfd5e3fc6bb5d94377a0ccedfc82731f8f04469834ccadff72831dc78cd7680ef44c0b007b26091182361a03c091de496f94bdbeec021888a3bf11ddcae618f732e60ec405db5b85800862210ec0dd400649cc78025309710ecd803c151e34ece21398d36802a9028069dec00aa48262,0x1de00803b6b2f7a99196c7697b34a000c9369a01004761900984399050443c211dec8d347582689423891030200a732066f03ef0117088b65de0f45530821dc8531aa3bd6621d0814766a98b7461d9547e1b4b0f0646993b5a788b729d87c190ec48752ef232a802192f4019ca7f3084f211a36fe2c112e33bb5705c433945e2,0x4f0548c08625b34e568aa61e1c8d3a4420668573119b045d38021896ed2a1d980b4b8b6e7328651c7660d6faa61df88eee5730c010c47d308a6173fc0a8472f808729c0218bbe719820a8971e188d3876e7aedc57c5739918dd93a3d531bcd04620a48ce3c291df08d364cff5a251800e9007329c0200d4e6ed54410f0431cf5,0xe63787a0b58af19d0d102c43c51006a2604730f4c08a2a984622731d82dcc019488e66bc621bce75317a61f4c18c2308e66312c4239e0dd50f1246a034f5a03719aa24e1beedbf802b128ec2e5a51bf9cad0b69b441ce08788234f9108e451be6cb530bc6723045e2edbf802b1a718eea28fcd]) (by decide+kernel)
def stopd8_88:=stops 40 [0x379a64ea0f78df01e9adaa1286fd53c500036cf80e34e8919020d5f7801db5097c00a6a9f91e90dca8afa993697e42a6b69968e8c8cc54c50202c6e34c99478b57df6c314df7db007b680e34e8919020d3d2284be00404204fdd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_88:stopL8 stopd8_88:=stopg8 (stoph 582 3454 [0x406cf1c0379e6f63036749b384772f90f18708f64d972ecd9b26cd137cd992ae6cc1e60379cfa30469739808f64d9723b0a99b613437eef68afb70683c59e684ec5505d7e15d73979fc6814ba5cea239a970c731d8048111cc551bfd44630043139c08cd9626ca925ce62be3b8e63bf1d884611d09ccd94201005046f90482f3,0x840534223a9116c889614534d51d9cc43b3004b9399ce946bb8c46368c87a636889b42573c2007421e9aa514d39c76012e4e606d01a8876801b4bc8e3888e3209bf81b3a4c088e228086206ce10f4367c81b1472a88238482108f656dacbdfaa21dc71602380a361080401108d973deb991a4638f231081618fd11cf16e2a8ec,0x38f22479023511a82fad00da4db020499108e690859b5e59c5515cde108e7de1e86d31a8817a86d71120013088020088c200883ad0f1c4be876236b491e00d063822f18e08ba41cc66d6136ac9b5447600e8504d0eccea3a88d0692cda926d414809726d393698905447db2878d2350941b4041170bba88966d29a8843b8e1b4,0x360c94c6f3997a0b4f4c378ccd6803e1051f836d08b3608a66879226d99308f441d8a466d4025c9b646a211dcd4025c9b626386d39a8817160024c804013180220f7cb024cb88d0954c6734100261020b0905647dc23]) (by decide+kernel)
def stopd8_89:=stops 40 [0x328c6f801575ae1df190bba88be8f1a37c03ae1de97c0089b1f1571be10699ac7cf76fbf3ee2df0838cd5cc050bfd1d0b7b1c0420d97f47a63e98a83ee99428d8305401bffd1f01c69d1232041a5f00edfa5486e743094c9f46c112a008baa8fdf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_89:stopL8 stopd8_89:=stopg8 (stoph 645 1148 [0x27e8d35309b7e4dbe28268a636e0d42ce89b7a4da531c36dc9b484e6379a9647d30ba61a944c0b4cd0d4c4dbc262823f26d4c7cadc6a4936ec9b74436e49b7043196a4db726d89046020b48ce3ca91e508d4a400648a6a4e46bf36a11cc41b6c45a6741b6a55d00324055221deb422a321deb36c48aa00884102188ab63f16eb,0xd4400d64b3926e0937009ccb2e26a798e1b0c430ba61a9c4cbb26059b0a53343551371098fd312f1a9a509541732e89b7a4db221900ca41d905e482e23f0110f3247982354905cc80652843b106e191699d06e11575908e7ac421d81b82446d91a9dfa32321da0370099003292fa1e58eb0a06dd93f46d44523cdba205a88db9,0x9b9a446e613df372c8ec666e31371481aa463fa86a99047baf7c32678346881b966a3b4730d512827848820ba984852003a10daa28d872b1b944121cdb01a89aa0560064c7154402eb00d4503bd2e95cc29b91218a01a8bb00193b03316a5d0ae06e4901214eb0372086e393718a1dc710330c0aa3b114c37148801a8a1d981d,0x459c1a324dd721ba643d0dd62b07a1baa706e61468d11d81b904a67be73a88e660dd523b371c86f8801889efa30b375080c4520c442ecdcb26e995ef86df936b098dd22806221b2c51b125d9ba2459ba0479a2356914e0824510cee22006226aa1309000c9551236f89b5659cdcf202fdf261b2a59c3620bb46e71017efe1224,0xa986f39d4c8d1f2730f4974730f41238880dd826a98967310091a4c2459a61e88e602]) (by decide+kernel)
def stopd8_90:=stops 31 [0x6f94ca74257430547874be7baa7fa071b4f6eb46f7437f47914744c763ce82e6cbe5622aec7dba50c0d107d32946f8075c55e320df51e3d1bd55f7dd76fbf7421e32df6cfdd0031f18fdf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_90:stopL8 stopd8_90:=stopg8 (stoph 393 3545 [0x60b0587d1184902011642ac6962db44536389235201ecc28c77e29c1db88d5c44f807b243b4006488c8cfa3077e23bb9083023f19100edc46ae20b8a744c84922248901eca4731ddce0662d642b88b6e2481284f8ea23990613e310043119d441061ade219a81026a475aae9730a11814400f64431004310284e8ea2403d902e,0x449922312e3b08f020d03b11d47686fa84534fd3473df100311b31814c114d8e598c447880a60f446125485225b1c409bf983114d8e28e210f3846b2260498290dfc4225cc5a6092a63fc5225a6318c1be37f2f4400ea4c56983998cd08a6d441808b6d440b0125094c0aa6289264bd308b6161d4d8182009c200a848a6c72a4,0x56630298163d6698c879d3ad09344a623c1ec616234b1]) (by decide+kernel)
def stop_d_8:=((((((stopd8_0++stopd8_1)++(stopd8_2++(stopd8_3++stopd8_4)))++((stopd8_5++(stopd8_6++stopd8_7))++(stopd8_8++(stopd8_9++stopd8_10))))++(((stopd8_11++stopd8_12)++(stopd8_13++(stopd8_14++stopd8_15)))++((stopd8_16++(stopd8_17++stopd8_18))++(stopd8_19++(stopd8_20++stopd8_21)))))++((((stopd8_22++stopd8_23)++(stopd8_24++(stopd8_25++stopd8_26)))++((stopd8_27++(stopd8_28++stopd8_29))++(stopd8_30++(stopd8_31++stopd8_32))))++(((stopd8_33++(stopd8_34++stopd8_35))++(stopd8_36++(stopd8_37++stopd8_38)))++((stopd8_39++(stopd8_40++stopd8_41))++(stopd8_42++(stopd8_43++stopd8_44))))))++(((((stopd8_45++stopd8_46)++(stopd8_47++(stopd8_48++stopd8_49)))++((stopd8_50++(stopd8_51++stopd8_52))++(stopd8_53++(stopd8_54++stopd8_55))))++(((stopd8_56++(stopd8_57++stopd8_58))++(stopd8_59++(stopd8_60++stopd8_61)))++((stopd8_62++(stopd8_63++stopd8_64))++(stopd8_65++(stopd8_66++stopd8_67)))))++((((stopd8_68++stopd8_69)++(stopd8_70++(stopd8_71++stopd8_72)))++((stopd8_73++(stopd8_74++stopd8_75))++(stopd8_76++(stopd8_77++stopd8_78))))++(((stopd8_79++(stopd8_80++stopd8_81))++(stopd8_82++(stopd8_83++stopd8_84)))++((stopd8_85++(stopd8_86++stopd8_87))++(stopd8_88++(stopd8_89++stopd8_90)))))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA (LA (LA stopl8_0 stopl8_1) (LA stopl8_2 (LA stopl8_3 stopl8_4))) (LA (LA stopl8_5 (LA stopl8_6 stopl8_7)) (LA stopl8_8 (LA stopl8_9 stopl8_10)))) (LA (LA (LA stopl8_11 stopl8_12) (LA stopl8_13 (LA stopl8_14 stopl8_15))) (LA (LA stopl8_16 (LA stopl8_17 stopl8_18)) (LA stopl8_19 (LA stopl8_20 stopl8_21))))) (LA (LA (LA (LA stopl8_22 stopl8_23) (LA stopl8_24 (LA stopl8_25 stopl8_26))) (LA (LA stopl8_27 (LA stopl8_28 stopl8_29)) (LA stopl8_30 (LA stopl8_31 stopl8_32)))) (LA (LA (LA stopl8_33 (LA stopl8_34 stopl8_35)) (LA stopl8_36 (LA stopl8_37 stopl8_38))) (LA (LA stopl8_39 (LA stopl8_40 stopl8_41)) (LA stopl8_42 (LA stopl8_43 stopl8_44)))))) (LA (LA (LA (LA (LA stopl8_45 stopl8_46) (LA stopl8_47 (LA stopl8_48 stopl8_49))) (LA (LA stopl8_50 (LA stopl8_51 stopl8_52)) (LA stopl8_53 (LA stopl8_54 stopl8_55)))) (LA (LA (LA stopl8_56 (LA stopl8_57 stopl8_58)) (LA stopl8_59 (LA stopl8_60 stopl8_61))) (LA (LA stopl8_62 (LA stopl8_63 stopl8_64)) (LA stopl8_65 (LA stopl8_66 stopl8_67))))) (LA (LA (LA (LA stopl8_68 stopl8_69) (LA stopl8_70 (LA stopl8_71 stopl8_72))) (LA (LA stopl8_73 (LA stopl8_74 stopl8_75)) (LA stopl8_76 (LA stopl8_77 stopl8_78)))) (LA (LA (LA stopl8_79 (LA stopl8_80 stopl8_81)) (LA stopl8_82 (LA stopl8_83 stopl8_84))) (LA (LA stopl8_85 (LA stopl8_86 stopl8_87)) (LA stopl8_88 (LA stopl8_89 stopl8_90)))))))
def stop_x_8:=toC256 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:3631=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 167 167 3631 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=3631) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0x58408d5fdfec9210428bfbfe9a5ffe2fa262bfbfe845fc62fa126bf857825f5c04391c05011c05691a844082a51c0429e8d562045ae8e02948e0214546b1024701090a3bfbfe827cff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 2249 170 [0x2599f2a08dd4eae9cdd32a15ebead948f833d9b8dd2e02822f4c08acd00bfb2d48f0a2c74b6cb917bf05fe47bd505cb6e6ba70c5314450dd5b415d05ca2292c2e7953827f6e8626533e598ea4782cb63a67e5e2b38131274a5e55fcbc3d9562cb2a33f2cace227845017292c2f2bf9459f49c5cbee585f5fc05d16a67a714b1d,0x9b953928ca0938ba7376e5139b942f199db67b45a9cc5d3d4976e504e6f9ebdaf8f015387ccf954b4e944f511505f7f62bc511444782caee2d42f7d477c22bb50a2b94a66be2b0b5314452599e50a15d2dfb289d5f773153789c1647953e289fdca2b57c97533e574a829b9777114dfe54e67953bb5455736b5f578a63014f65,0x5319fc1501b99e8a3a5165565e9f15399e5451df0a9c2822af6ad3349ec63a270a5f5e8bf3225a10bda03702d3cf09667d3a513854e0af16bf272fc3cbb0b41879fec566e5e20b8c938610ef85c9a335f2bfacf77d38574a9c17eca8427453132a3159953a2fb232d48f0599f04e3b6c4fce0566549f153e1f4aa1229ecc546b,0xfe513268516ff077e247b232b5a4b288dfe67a71d2fb9751dfc54de88b5ff17d89e9d272bfe43be108c59e18a3c71ebe5837d97fafe15df5bff147444b4e67c16723cf28ba84d17a2c233cb4c2ff6533cb63a9c59505efaf8e651c5842415f96985e9c31445105cf42c0dc561794c51dfd0ca3a54fef3ca24f95e7e1d2d956b8,0x41515385f95386c969fa7549a55bfcd9288ddfb0871ec8cbf77c94695ed355a6ce3689f92ca2a0d45dec4588d153be8a84efff261bde7bdff2ca8a9142aa4d4f93bbe09177f8fa4bf629ad0bbfca3be54fdfcbee5a4ea2b4a6ff251bb4216577d2289d2db126697dcb2eafd8a82d7e6ff281b28fe5f657e5d622a707f2a746ce,0x67a74e9cb79f86bfd3cff4634842cb9e9144e96dfbe6c0b53a2fc5fe0fe5c5f61ac454e0fe54e8d9cc28b25b193f98996982d409a94b45fe52599e9c7413fbe6545482e2e4f85d1a177fa71df2cb28b7b44f8a3be9d3a7f2d27599a537fbc8d210b2bbe9144e96dbb13fdff2f7fa0a8a905c06caa5abcda9ec29b2e15c6a2eff,0x7416a8a8a9d1517153e4e9f14c9cc9d3adade71635fe9dffdd8ca145973c4ee96d94e6bfe5953a0a962a2a7a9ec2e4e9f628ffd3a73274ea3354f6979a58d7fe28c74a37ffee30259a5f37679cad399a8135266a4ed4d9a73535aa2b54e6fb28ffca9195154daf299e50aed7e74b4a0bfc965e682d5171538bfd05c62a7f664e,0x6a8ad6b9a5114c679459db82cb56fda66d549aee2854f93e4f8c53274ee949c68bcd3bb0d4e9d392f27753a18e047cebc79e3fd1926d739a5434bd6994d361a8035076973e270d2daeed753f3d477a98986b82e2289399e4b3d95dc6e37518bd18fc4753144d362bd7f240d35496edb3d98a0ba268c274e235ee585f87527cfa,0xb9f1dfc26ed52da21d37c0b3da6cd521b9e50a9d274511449d2749d153a74f93d58fa4788b6936d2c9a63b71b8d3c5a7fb50d6a6ad4f1a2b4d56dacf34b6d6b42c48d0b0bb53a733e27049d5b68db2d436ac4d4ee94c93d4583d105e69edca2bd7f10934a40ad2a7cfb5cd75fc77a3e7d63215a4e34b16db98cd36da2bd7d34,0xe297c4c473287d437c2281e533dfc66be7c3f464e379968d30da6db4ef687a0ad465b1e943502d5d68874dc453985451df4541475608d274dc81165e3decfd2cbe3d28697f17ecbca7313aa8ef99f90d3bcc9a0b9fd739943e5e4f8906a2dda71b43d0d6973e19e1aeee7aa8b099c43b8dccca32bfe7f0ef993857456dbec2cb,0xb5366a9ed555ab3b57969bec9b5a26baf7b5f56c1ada92f9aff2a049e540962d3a89177f8211b56e06a3b3192f3e539a2e4072328ef94757b8f274df6165e48936960de664b7bcf06a06ddfe534f1db797bfca274e05c4d28e22a4e8a86867b4fb6e495a9a345a5a26c5aea3762e78799f731975cb511567cb1366c794bca274,0x67b658689136dd0aeb4de3e9b9687dfd683a173fee1b6c3ad88da5c17bebc2fc5f09f2292934a5b94370a1f1d288a60b9e9fd92c7405e43b735cde9464434841b0b34506360d699f1d291a2405a623e1b9878da0e99f2dfb398508f9a597cb163c6953e4f939d8ee4706b4ca1a08ccf1d209a4b17f936d2e1b8f86a16d8d5a91,0x179cbde3e9b16a635dd0c62b41748da4b35f158dfb4c2288a4b33ca153e8d322dfb33eee0ace629bfca8a67904b4105e27445f34db6a3d9bee585e93ba0b141388acf213a0a84e9fe6d064b4d311a571c58cdf0c64bb4285750]) (by decide+kernel)
def stopd9_1:=stops 40 [0x111035d3b23047881a215e99520c94191822b0e420d129204e9057924ff391f7c0272410911035d03553b207ba30415b47881903452a2344448c93c25246c813a7fbfd8258ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 1874 264 [0x7c773d3be8056086b9af881667fde785f4402f9217c1105ee56a816110ab88528427921219020a255b41de20da90189202f449fe09d11d52c2f6255b5985d042ce217a9467c0bd087dd02f32cfb204156d0bc8882f123a059c440b81609c179b84f042422ea089c841245c1ee24b417d7f420fec1781a99e17793da7467d4b1d,0x4f4733fda120afc2c434c2f09f0848e430452440e49311e81606e2b1060e4cf0c18d49618291d057c82bc4cf8844782fd860844181997830221809a8b7b5cf90ea0c0085fe42fe2a399f80dc05d0586475028842f09ec848c55e022835e81ef3ec2fd217e1c18566f2c5502f128c82fb23b877f04f442453af85ff0264413126,0xd03385dfb417d7f080d1466c5d3f0c5cd4cf0c58862a474dfe27e140d0c50cb03132062471ce841889279fd25fb1058a40f19c27e213190924ebe7a8822a2201ca22960ce0796d1c7efbf9bfe580620414b0b3ce3209f484904cb3ddf0d7c5cbfecf0c3c9bfddf0c38861a40c30ba0b9105c499f0c2c861465861243082ce534,0x424c20bf34bfc9682fafe0e1fb411ae8c5f998cf0c78863a4745fe296735fece6e7c02e18e104179100c6c92ccf0c688632477d86b0abc85444295233850042652125942e73074c83a44cf8e811615fe840396444782b2410c7ef735ff83182ce04c405a041702c632c2bb3ac2f2bf84fe426421251127e822b210591707c092,0xc90d4cf42b86387065249619415ec310217f1416e10b4884e44cf8824e28022d210615707c483be41cc20db10f067483144327219310c949edd8f05eca05828c56be09690478ba5e21d1df0c908ce8170f9ec963be0504424d283232191133e3a8c877d06170c849ec320218f9cfcbff54c0b93c6c05a242585e57f0a0484cc,0xf1e7302a8b275678b87e00bb0816e90b4c92f6e178050640940849e4bf68608b8841a45c1f220e69a9819e26c2fd7ed823e43f1ad8dd0f867a4cf419e10cec87bbe19d14ee78aa4b30b86724338219b9a99f0cd8847440cd4e4810b3833421999d7c5fb033222be0cc4866045fe19790cb8adff832d21961c0656432a28211a8,0x219d10d3c869c434d39df0dbfc31124c03e2112cf602e058e77f85784d70a1084a24034c21a590d28acf86925d08ec8608bc841c45c1f32b7fa019f2ec18b283777c812022e7a3591ba1810c283482bd81a39f70d18f7db3d87c154460bfc820c8c0ad1051ca0afeb3ddf0345380d10cb0d0c99f03423ec34121a017433f219,0xc9863644b5ec2dcd70a1484a44036221b090d80acf86be5d08f082f97f839c6a606809b0dd204888763571a3021c706bc4c1ae90d70eb67b31bfea06b67bea3ba3239c0992dd08c0841e55c1f43dfbfc57afdb048492c35a2237f99e1ac90358380d5ccb4bd96c3562ee0d54a04ee835431c46ffc83533539e0d488e81a89035,0x306744967b1d0a708814e2efe17ecbc3d03542ef86e047447b25a133306de436e267c77050c425434c965fc77c0149223d82c36d39f519e5fe9659ee8b9ccb5f0ac082ee8bfc1cf20db9a60d0906308af5f04b8824641717f86d84c6786d640da8a036932c0da0fb0d9c86cc5dc1b2948427706c86a4b0d488067843632678bf,0x20540e7e17ecbc37d31c0d948832a21be10dec86f447477c30121bc93d86f049782f735ff5f0b788fe27856242a321bb90dd899f160a2084ac75f2bff343bf815b20a590dd49ec37421b99cf04bc824847318ff83723a9a40ef862470846f84059042bd38287212a905611890840b383ea7bc1a220c6905829470acdf19e1b89,0xcb3de0be085be72dfe80af8a0381280ae4a0acc854a429723385144267212c1312f9846442112bfc0744837277f80d21018e2037a7034e507004c1bf9c1bf140c9977ed210b0544e060ccc66d73caa2c906564670c08a11b94c2b221521c1449095cab0e6900e8106e08783466bc160a61c2b372f106e247433c24b3d9cc29e2,0xb485ce42e0216a10e44872042b4215310a608828b213410964847a68475a308e0a08cc842457f871e438e21c690e308716438a21c490e2082e0416a20ae90548e7826041252a1e866234d1b88dfc7cca96d08eb47848d51df0372380371201c3933f01ad9c1aa900e188e86a4439c330283183bfc313280e148708501c190e08,0x152da9ccfd03a222b1f40e84d4c3e93e303a021cf9370e78d474c019f90cc8ac1849105f442ee282e1216a90ad4854e4299260a3084d2425a211f125f35fe02d64582a673c126281e065e34b1db7d1f396bff7feff037d21ce90e7080736439a21cc90e60867c4331220e5c872c439521ca10e4c872443082182102f9217990b,0x8445ba8ec703c3a625b1f40ecc8e82cc5e81d911d2dd4d99c39e5c03ae20b23f9a1d2da04ce2f2c8fe6076259c3b027381d79a620eb882c8f1d2dcb33e1d69c1d6125d64cf2d6b846e73e1d59316c748f258b59fc1d510ea4f3d47703a821d390e98e05c9cb08d8874a441d21111e0b2d92ddc1d19d2f9dd3d3217271cb6ed4c,0x841d811f4a63792c162b2f440b2591f1cd5360ea0880edc8e96ea68e076c43b5261075e69874e44076]) (by decide+kernel)
def stopd9_2:=stops 40 [0x6082b68f1032068a344a4813abfac5eec2feff649082144348262811024d7fa0f97d6850df20aa81b503ae1956f90c9c343b2f91a1497c8e4e1a2d57c89b6010ff391f7c027241015eff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 1074 952 [0xe7c45b25e18d743d1060cd258e84cb64b30c6ba62b382300b95998b523c176e956d2cd960bff7f932d773cfd2e3682355b9306b08d25e7d7f9bfd210b9a5b9e8c01aadfb765cbf30591e4e32dd4e72f4bc61b3d49749f8323c9468c466c6b6d60dbce59843785060516062a9cc302c43e94c8f3982cc5451d36062029cc8f8e6,0x782cb63a6ff961311af85e17fc2966d70599e9f02100b969a29cc596c767f6cb29ccb95b3dbe3a5b5911e4bc80dcc8a3b33345a7578db725687a6a8af223c97af8db7256951be2a7a91e0b42e4c43a4b40b95996fe68edb0f99036a630b106893d4c8984b1dc79a0567a88a732cb4de88f0592ddc9f9d5f771140a0b23cb85c9,0x33fa6098845b1d2598aa384f6a88e463a370dcfcbe35a73d417292cb515062a82c8f67551d2de975c628273170bf0ed42ff2f3ce9a0559670d46096239e72de15baa605c9a360961795fcbcc5ce11a4782cb63a2ff96159ca8e7029311416478e96d0786d459682bb03c672f7fc1bfe5cb2b3889e100b85961795fca9f8b96a4,0xa9345ffab379f46d0ace541545a616f5343cf8a5a299175ba203c6710eae72989c6733d18de2794cb71da9bfc6f969ea6251d48f058b7373e53993292cafe20591e4b2f0dea20a2e15d292c2f23d2461b8e99f23c28a692d3aa8ef51134fa135da0ce7a1948cb72f1a15ebe278d446dcb7426940a62bf9ae9d0844b3226a58dd,0xa8e9844b2d4cf8e2a8b62698e67b15456133d97a17ee8c3d105fea13db19ee5959ea0bc86ccd51a227f8ee68d33f2ea2098fa6a8d1de1189ea141389392cc61b303f906bc7ea3a23edd3dbaab4129627041a6b7536bc8c4131d3d995452e938bf87a93448185e61d05c3566988cec7cd1c7527f4f182c8d8478df6f18bbb123d,0x544e076345a8ea77188996c0a4b37f9fa228844b028e878663d06980f2dd98cf668147440b292c2aeddb93993a19c112ca4062d512c62b879444b21c60e97d4405]) (by decide+kernel)
def stopd9_3:=stops 40 [0x24c227d9c8fbe013920848881ae9d91823c40d14a88d1112324f09491b204ea2c424bf9a2a0117d1073fbdfd808e41ff81cf1fe723ef804e482122206ba06aa7627c1eeff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 1259 1057 [0x7963d31edb19cc5ffba377a6a4525a0531896c6739ce44751be7c72e30292c42ff0f4473d5058b5ccf2f42f102c8f2594d72d19417288a4b371ab8ca3b534e8ea2259455a335f33c48e3a8ad428c44c77cbd0bc40b1bc961e882ffaa2a82c44ccf0f4d7c561e88a2112c0a3a3e88b51d0996c0a4b17f820987a2292c42116c74,0x2ca6876dca85915dba2a82c8f127bb6d7b8ddfeecb9f29cd3a05845b1d4734525da6d165d7cf96dcbd417271e96ddcf85138ef8450282c8f74a27b728ad5f979bb4aefa8d44f12d34780f19df4685ce67a8da91e0b2def8c5fe7a8d972fd46c8673c70e469d238d2c680ad2313c8c17871f33786efcdf45a9d38548ec46a3eec,0x91a1f2984515d388453188c174d18998a6c699a696c3846fb74c144e9e398a4c8f7bdb9f0481dd52597e7cb8a93a550a27b728ad5869635f1c76d292dddcca155447c6d2cbe45c5f81a54e6f95d2a6f08468e30591e3a5ba8bfcbcf1428271389d3a70a9f9953a74eea770fe76a7cf88ba9f34f4eaa5bbbf134b4f1cc4fefb4b,0xc609f94efc4f116e5346ff4fe5856729ce169b7a7b418fc60909a31132314b06703cb77a3046ff14b3bf97a338c3d11401a4a2889651d651b8a1e991c62611888f0598a1bf4c0aacc20591e3bef1437ca143d101f8c42c8ea300d25aba88773d9ae51d4b231bd3c52a33d91e18eb47716a203d182eb23a9d7b65945766051d6,0xc54cb6050f9bfdd0a61b8025105d3a8c174ea009457b697a2b2881651dd1c461594744388d3d16f0874b533f06c6c23238ea388c2595fc2f05f1461cc2fe2b03e2ba17ff397cd9c39e5ce6052585fc5607c57f6763471d42a53191ede39f1a006821ac460be18ea2ff447ae7a5959c4cd2c905e8a3053182e4f8c2595fc2f05f,0x42259eea1b16c6d23117e3100d2519e3761711e0b3708c5ffcea25b19ae448e98840b33cbd158816479cf16a228e89e7a33d92d64653999b464790a34f437e0cf188e65a99f8a046306b18cf6a3a8efc71dc962058de3aaf17a5328e84cb51a7885505d4cfc5e98a3a0b8fe3b7a96c0a3a2ffc16a24e6c0ea1b947417c60bd58,0x2d9528e13daa5b7719fc2e65313c5756ede37d192c8f0596fdc62ff02f301a4e01a4981a74e09d39f8d1469a3ca635f1b68cc26d78ca9c8fd31ee8f8462ffe790fa27a50c06920914f4bac1218842b8cd148c06925a3]) (by decide+kernel)
def stopd9_4:=stops 40 [0xa48d88604eafefec374fefecf02c424bf90218513ece47df009c90424440d74a88d1112324f09491b204ea1042886904c57f18126bee5683450e5a0b6c268826909ba1cac047f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 1116 254 [0x4133cbba8ef1c26184ce34d3a2e11d91334d48f04cc22c4cb24b0b86db1328e5505c9cbe02d1ae8b847444c92732d899049626391784c62731314898873baeae261925898444c122dd1300897e79ea3bd4172625f11097a444782cb6ee04bc2ce2309766582c8f116dd51c48b96970d15abe23047242e5a60b86888f059496ee,0xdc4d6273102e0f39a889fc4ce283bf2be30b96ba11cdc09b0404d726135898c73832c69dfa20b8683b6c55e8eebd4c6354565b1d05e29c73185515fa1ba10e96f5b1354ea8ee9626026a176d8473554592c1ce2bd7cb62699111e0b134892ddc4736a0b934736681708f0ba4782c4d124b0b96dbd6c4d03b18e7269bd2dbbadd,0x84df21e8ee1cad26212b1d15b8e13311f50596ea33c239882e5a13137888b751d2586bd49739881e724789864421d2d85cb404d7284fc4170d0989ba442a8e96c7d31dfc40cb1098ed4965b0b8687a223c4c12084dc22318409b675f116ea3a4b04da21e884d920b932dd47416acbd39c43b5316c8f0581b8fa1310874b78e72,0x4782c4c024b0b9684736d96c8e689c24139cc704da31cc27319704ba209aa79e023d247344e522721138c89c45204ca284c62af1e7312fc878044bc2b63c5cb44ba3ad8ee26f944be35f1026c104d62533989a06a37899e4421d2d9816172da9844782f5cbd1596ea3a0bc09c26a6a96c7440270105c7723c4c42210e96c1747,0xac4f61850322b8281114049b82801013d88048242402edb1027f942309fc44fd227e1c172d427d9df189f444f9227c157c13dcba27b113b096c1e83cc4f53bdf9a789e84596056cad689e644f22278959f2e1b84f03cc4ef227712b5a7becf9b09da4e609d844eb2ea56e5b13a889d253c197227415509e097dcc5c23e24736a,0x4295110a524c2941149c8a4c452538524229191488e148482901147ce14788a3a451c228d914688a32451820a18450b2e85ac4145c8a2c798a2a414508a264af68a245214448858a2063d0285976dfbcf8a1e4c287130a1a4c6d2c1714308a16709ee42432121114288aecc5092028410fba0a0e4428312d8a0a44cc50420b85,0x285522615449855022a79054e390a9a798a98454b20a085d961221cfcb1528b3ac899cc54922a41151c8e8a0840244267c5463523c165b1d0979f151482a21150c8a8450a8245402853f2214f88853d229e114ec8a7450a7245383cc537229b12bda29a914d08a664532229891430ba16b1cf8a60414bc8a5c452d2852c22959,0xad448f15a482c56838d757f5e159c8a9049628d93d89f2402472856622bfee2b29a8e82c2feac56422be2b191588985612215808ed4c2af915789ce17f156c92cc28d1146489f0698e8aba42462ad0de2ae10c2ad9151c92c51827b13c55a35111e2ac91d0dc770914e156082ab915588aaa50aa84553]) (by decide+kernel)
def stopd9_5:=stops 40 [0x1a41315fc29c22fad0ea84419b0d0618442e507070882321a141088d067844684d4220498ff391f7c0272410911035c6209e9fdefe4022e1d9182fefeef17f0cbb868a544688891910cf0ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 1487 1387 [0x70144f864e58618f1462219a126d0144893fcddbaca77e53bfe868f74f49c97847b96c4e9f98a7be4f280a24e72982bbefe2098de0900a24a9fdd77f3ff6fce4180a249cb3568fbffbd65e70104944fca8f74fc12efc7dfdd97d1ee5b4778c01448b286fb4d2f7f4228533864b05e8c74a30c99a8a00a253cb5112ca20dca3b8,0xd31aea2d9411401289a5466bf1f48c565be96dc252c4e223c4e80114d0689cb0e31f28c0a468690de74196a5bc4e315457aeafa4e4bc215cb627e6616bd900d07153e23c13abe801148078d695f8318b4c67b0e69ea5b2b1991ad5a57ca6e519ef215cb6130d1678de7da5e65def93d02e50051215d9af86f8e27f749f9ffb71,0x1801148598cdb23205ade96f586e298a05a99387fc17475633688fec71cf70a768593456d6a8d74a2749f900094423f030b467e3cb231599a3f7194ad2c1ba9372ce88a0ad8094722d952a89d0546305f2c7ea3a8adc04a3a8b6385a8af05427c557ca013c7002510f48f4286afe1988d3d2c695c63c8d597fc11f58c9e6952d,0xf10325182f991f51004b1351abee96f3e8c09632a3b51e28d5f9657342d5ae97ade69d389d3a717066233f18028908c6863e6aa3931d18ecc77634e9ca86ba58373e732a049e50144a742c8aef0aa0b23f54b6b0407eeee0cc7cd146b2301448e23c7bd514969e4eb5d8edbcfa755121dc641193d69b9f29ccb63a5258bcfe0a,0xc08a693ed106c34051270b4a2dd1bcd0a43c0b3308ea2ef185e45349f686ead3dc8f3982ea2bc5a88cc1a1be43c7631014447af8ca3a2cf1a7e7188866936d1df716e291e4180289251e35d5fd7323e7192c866936d0c769a4d0dc5a9e2bfee37d47417513d5c71189c69e205888f28ed45ce3110cd26da53dc5b9142812c726,0xe4d37a5b7702c8f4e237d1e4008a51ee9e42b4964c34ad6a15c2df06d02f3014480a24211a713998caa23447a7631b78d0022913a7cf1ed8d5ff5190ed235a5134309aae6534a7db7776f343e99486028915f0f74f4028941b8d05007487a3760be647abe02894b1a108679646ca35cc0452893180a26a473e34f6a33dd27f78,0x4596a0094584685fb876f38d2f4b7e21b5311e3a8012887cd7c504e22ac22e0a09c2fb1d1380cc53d44515416478845b1003312b37e5afd3403d0e00cc21f76dfb285138aecc0b6fbab7766a2dc7a3a4b0fec56705d988a0b23c74b78a81204566207412820939e15b2ca2282ecf05b73726ee0ddc5afe807f10fbb801c0aa82,0x8a4a223c16525bb8bbdc07721ff4e85915de1541647aa96e38ea0a03b929ff0aeccee91496288c3003b90a1699ff2d87e206bbda34b5105574e1ee9edd16f976a7a225807ddc51182853fe2b57ca20ff91e0b292ddd510af5bf26d1f440ea0587c327404d5ca722dc9c8f28de2d38596ee29cca816116c751914968bae84993,0x54a7e5b63988f059b9af511476a2b102c8f1dd529f96d8e228e97a23308cdcc4782c4d1dc5caa0b9345b65549aee0114955f316a2c0c550591e1e8e98a148e8a4b1a46551466008a4b71737784d3f42ab745b3aa683b1c47300fe8e008a4bee515abe0]) (by decide+kernel)
def stopd9_6:=stops 40 [0xa88d1112324f09491b204e853a15f83eb057a06b439d8ff391f7c0272410911035d3b23047881a29511a2224649e129236409d4588497f10f47fd20bf852a3fe9408ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 1511 1554 [0x931401fca88d8c65b00453864521e832210643385686422032090ffbb86403bdf031f940ada18f8a18f480ec463c231d93fe2770c31d1007620c7246383a9831b918d896c635231a106648c6641260cff8259f0b776d9ff18c8831894318118bca0076231710cfc3edec5a218b4d330c584237683306a2287fc7d2ddd56cffe,0xa32d915f0cb4465926e219348738de75b52dd7a3a85343e65aa20045232c1b7195c8ad00cac46552008a5dc8195082194ca01148ca450ca2465023279064e232697464c200fe463923259483996c64a2324901ea232411880808a460c07f2735d1b58cb6008a703239432311d007f23171143edec5a5b8c5a4e63b17341e9231,0xcd433710ffe19b4883719b098770431a28ea4b019ac8ee066a28fd15f4334919a08ca07976c7199ae866722f73081633311d5786652219908cc64e715f19808c9e69986623cc34bd30cc26a4b1d3712bd50660220dc39968ee211c7ec631e23c065f23b865e20b9864e3cd379b68cba457661d4373d1d44da1f197088c205cc3,0x41890db8b8c3e43fe235c6fc9fa08d00809f717327467b3ee33d119e4dbcb3033c140b0cee508433b14867327fc99867535398ce843fe33991193ba116c195c8819448c8c4ffd35dfc19e688e55bd835d19c88338901992338106608cde462336fce30f106152a19ff104c6ff7efe239f7bf7511bbc18965be75dfbd419a0872,0x28abaa316d008a46432031e118c0cbd4671a23936f5cd7468920d104e681ea2343907a48d0c404520c2c503e7a0c3c3311abf1e7342c8c5c574d1e4342904342103f9df78c34193545b219cc93a832c1103291191c8c764ff8c5e524fc19d6ee51bd7b468235398d0243fe3399e73dddc55121a008cfe467e233e91d19f091c3,0xa2bf51ea88565bf22d0f4e7187c3192c08c868c21312c3221018f48c6265ea336de6724deb5a02291a308d2e6a5bc340915457aeaf8aa62da1a588d2a4694234991d1a48f38b9a804520c2e4c3e790c4afebc79cc3f1ab8c0408ab92cc2ee8d2270d20468f21f1a38cb308068d35103461433493002291a308d166a619d0881a,0x91e6e6b97a2b102c8f1dc3501a8869f23a033191a788d3a45c5b4626261dcdc1d48f01a708e9e8c30d36507a2be868d233b919508c7e78c6c7199ae3e8ee2058de3aaf2fa71ad971868888fa82c759868f4b7c736388e61f0c0d346a21a648d3041719d887b8ca6418f8c72df1ed6f4400a243e2770fa5bf20d8e2004a21f317,0xd0cb46479cce46aa392dabe36718208401c0ab2dc87d1dd0d3654712bf869a284219881a0c9ff19e08d0246a72353119d09ee2bfce0229064527319009ff18c88e8d4a41a90831c91a8c8c5a46a234d730669a739c4b7ac6808a70c364833fea034ae0c305dec2b8d42401d36eebb1541647ee6763b70103387d29f14d8e605,0xd4435e13230bd1fed0e96d67f0d7641709e30d744172c8f10e860b6b3e63dc12c9732db30d875a70edea9a02291541647ee66e342976e08292da01149ffc7fc1a808d7246b8235b91ad880d6a46b4235991ac88cd44665232f1065c286b1235811abc8d5c418a4e565accb61e69c437ab6808a46ad235611aac8d5446a923541,0x36a10f4e701b4cd4c3a4782c15d4c5b1d026623c06d223bb00da24552d92e0da07738d9e437c5c06cb20b23c74b64b1af88c5079ec3671324f1b349ce366109886cb20b23c9635e10b79f1b289cc6c9236414090ee0f4b67343639258d8c46c522f5f3e36211b0cd41b089301b048360174160b60c4e73e61afcd4435f11af4,0xd530da048f108262258dbe4e60dbc4d70bfd4421b1c8d7c406dd273055321b3092d082627e2258db84b71c55304c6bc35259dfc06db25e888f1b14821b6888c5b1036c92ff5112c6d823a0dae44367923c436b105c9881636a91d56]) (by decide+kernel)
def stopd9_7:=stops 40 [0xcc9a46880cd27f9c8fbe03e207a82c10ec5f1820b687410a88d11117c6489c207441617c24858961023509098afefdc564fefdc3a426787090687f9c8fbe013920848881aebfbc40c14ef7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 1042 1728 [0xdfa617f1b88d443671a8de0365901ba898c0b3980dc24d5318098816479cf03749a9806e025b1d100dd041713cc0364123c06e72732861b98d4c368923c6cd20b13c006493102d58de2b75316c7497a91f50596c9861b94dba89e0b93a98a874012891f6c1b90881b8c8dc47037091b80aa96cc36f12686db236a1d75523caee,0xf281bcc8aa47b78de449637891bc08dde46ee2e8cd0fa2dabfec37e5659ad40999f71e3788c8ceeb7a3c16c28cea17ec23c6f1d965b051f4f3a0ab10a38cb044c028d39f8f2d8e82da4962e3f243721113a9aa4782d1497ced96f98dd241bb49806e520dc655f9c6d721be2e4d346ec2375923c6ca200e04ae1f3d6c4f1b98a0,0x116c6ef2aa68e21c1499f37112c70424ff115fd0df6476394c3723c070323b86f1c088fa61c04888f1be88e860d8afe207f88700260f4421bb8d445b01bfc91f37d53165b7052263c6f1bf88dfa41bf080946d87a0df646fa2a3dbc9a680251c0be0a40c78de21be492dfd68edb01be08206f7237b1437a91bd0c7b7d98d7428,0x1c70802091c6c92c071231c27dff0e3441744d099cc384933e38c9a91e0b2d8e84bcf8e3041c5c8e2c443a130c5e88c3879a83841438a93038a143899321c48fb40b33c45eedbf79f1c448ce3881112c70f23e814a130e1c4570f1c349897ae038610fba385923e38510709238414383915edc070635316c8f05c702933aeec7,0x44c5b1bc161beb8e624e639811cbcd4770168439312614b11cb89cc72d352d82c72c24b770e564972f4c85c985b763c72a2845e883c7292625eb839410bf9887273523f04f0393140b9cc4231ef5c1c9481e38d90724261c509ef9c788575ae014a9e6391919c7222378e424154c8720277e1e38f9312f5c1c7885e9f8e3a467,0x3cc1478e74798de39c9073d200e907382ec5807352242bec39792d8872322c71d20e784438d940e2c498052e798e76473a261ce091e39b940b1cd0ba5b30e5450e44458e38658e285478e205d1c28f31ce49cc7382aa2439991dc5b39a1c9c8e424962c71224f3f1e39b92dc30e6c474b61af873527be39a11bc7333ee2b80e6,0x27a05544bccf91e1e82c97874a2874923a410972621d1c82c8f1d2d82c74628df771da91e14d19613a98cf91e05524bc016d20bc478e62516d12c1c609300a64f3162c1cec8e8a474435103a1943a111cc08e564074123a011cfc8e7c471a238b9487112ae385923c298]) (by decide+kernel)
def stopd9_8:=stops 40 [0x283ae8d0d7914848588489f57f3352fe57874b09c61d247f9c8fbe017fe48216f0d54ec81ee8c12a2344448c916258408d4248410a1a468244d216282df05ba1a347348d0829a41997f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 1193 352 [0x696c7476024b16de3af90df30ebc4e63a0bc2e4d0eba497530c5648f1db780a6ca106bd4163b515e1d708ae3ad91d688eb26a0eb053d1cc757203ab1116c178571d5493963aa10aacba1e9ae22d82ea2bc3a99075223a89a84f17a6058ea0703a79f63a71a9874d2874c25e874b220591e2a8e96d0b43b81fd12f45f6843a47e,0x9e2dbc77823bb940eec4163b41077531eee843bafdb30ee870ee64077223b89963b811d3480ede50edc476d227c787f67053e476c35111e21dac85e1561a88e7505ea84d532f0a78c796c7476a24b171f87692731da0a9743b391dc5b321d9892c58e964983b296f03f053a476422cd5076324c101b9876234cbc29c23b09126,0x35be3a8111840b1e1c92cbc3d0997a2b102c78623bb02c78524d19f1e109af530f0647417515e1e0883c0943c0135be223c1601569c6e3b7123f6f8874f23a31d72d80efe4166f81df8a1df4a0a8489e3bc90e61783d6476d2211d68ec443d720b7923f0ef847744c1dec8ef44499a1501398ef246f35303c19a3510eca443e8,0x78c22108465ae0ef657314b88fa402af2151107952807ac8f2863c766233a1d8cee6206042875526f8b886702f1d34e40879321bf85fb2f1e489b0cd9c77e23bd16f1e449cc79023c7933e3ba1113312c078e25e2c78d2379cc78c3867877d2de3a0cd11dcc889881d2cbb44b058f16478a20157110f12497263c4133e6e3b79,0x75923a490171f87a0203ce908f43c5143c091bea08fc43fc215890a8ca17318148eb040f6083a4142e3f005604f71e7c9ae5e8ac40b1e788ee1e7487a6b8eea48fa98b603ce105d437c1e84c3d30ed4b60bc3cd98e6a8de20cee7be3b39552d80f34417ae637c7e8879923cc133e478899840b1e5c92cbe3cbd106303cb103c,0x88f5441ea498120487fa40ad0854c477823b61c3d4107a720f4c50f4a5731d7c8c0c475b226511d4881ec9074a2817022e3f5443792f879b291ee9087923878d20f484078c2ce4d0b01df0e07a32ce0ef247a222d4c4803cc3c2b3215291ddc8a3f0ed246f1d9083b41760f42410eb44751202c23c99847f217a0ac8854843d,0x883d07bb208963dd11d042a887b923a47c7b6226661ed083d91f60f6245cb603dc10fbb81edcba3db18f6fcfc7ec8337c7a5b743d23dbe58f6a47b42e8de187b32187b23ec33f1e3788775bf79f8e61d2d91e37cb1ec4acf84c5a989047987856a42a738b63ae11d4c92c8f1787a020f6041ebc8f5c47ad23d611eaca1e2ca1e,0x4443e493987be44f116e5397537fbbc3e416705d9887c720b23c74b7805c7c634dd1bc2b632c7c52731f108e8de0f86658a1b47c234c3dda0f7a65a7a03f7783e5bb6ff774d3e7cb53bdfeb53376e1f2dc1ddeff4f18cc89d06df58f824449a3be3e011efc8f7c4063cfb07bd212c7bc273071489e27653b797510f6e4421ecc,0x219f20ae774d4b56e286dc1dde4f30c6844e936f2c7cc3519c0f05c7cb2ef0f9]) (by decide+kernel)
def stopd9_9:=stops 40 [0x120a540fd09d21d5c1f8812509ce3f8057f92ff115f0d54ecbfb057de2064a88d17f44afd246c8b12c2046a12420511c281328d162285ba8d0bf9446848c8a172a341f6450b6d1c281caff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 1578 1997 [0xaae501448ad3e595d29cca00a24cf969955cd974b280289699a8572e2d8e8076e4233b1a78973c7116cb51dd4c3a37942987feddd2a049e540adf1702f6501a488c53c801549467db7536dcf59b2d02f87da701549567f80680d245505a7c78aa3b6f6cdfe0c79f60349965d977a731430e580c79f650055267c01a4d31da7cb,0xd09a68fa27bb6f288b95b7fb71d2d8de8c8a4b165d7120b71bfa282dbd59785704a37f28e8de5464f949651bf9440b1be981ed234f2a05b1409c73153dc56a745c2b7253998165258de3b6c4e056d5a229065b39d6465398de3b4ca4b1bccfa7a74774c4fabf7aa65e88a2a8ee38eb347d2dddb654afa7a399519fc0b23c4574,0xda4b50a148d0a4c7523a80249353292d3f9851152740249280ac4c9c4e9c42241a6741aee371d6e66d0ffc815c980c0493cd210b2808652289d2db1384b283265d810253a46cb00925d80ac40fe99bdcc05629ee4b7166dbeb28804921cc010cd86523491b28df464fe23989e22dca65258048177cc29e260339ef54ea6302df,0x6f2d4424319445a6a594e7292ca732d46f28e94cf88d46ccc7b04f6f6c45c64b1699cd14056227c49e6b707c5a00ac4a6378e96c960f6140cdcf05eb52461beb631d351692a303dc2598d3c19b21e7f012496a14d8b900924a036912794f62861e06e5adb71000815d133180924e62a82d3dbf8aa3b6f6c4e12cb1634f012480,0xbe166c44dd8dbbd353fc15d96b1bb8f418c56a3c91f38cf71902d209a473658338524e039928108ca9d3908d37953a7e0ce1a99fff5aeca3394466b192cf651bf946f15310576153c5946fe9ea37d4425f19445a6a596a2001d2b632594e637959816dd67d0576153e594e7288574f192cf6539940190d32d8576153ddc53994,0x33c4ad8c5bb9379f3cb01249cd01ece12c343fd8c836f38024902718de0b2d8e94415d854f960249c541ce00d042a7cb80124941ea86e589c06822a82c6fe646775b42c6fb4d0f362a6ed6d39f585c81ec200924e607b36e469f670941bd633685530221dbef22a768a2e9e81933eddf7940a8a9d18b8198ec7944666319aed1,0x2770ca9d04a3c5e306f079185a6010e69c66e68d9bc0b4285c20090af0d58c15f8d2126fc423409268e965373e4db42dc19f2eed944739d8c5bfb40064df8cb645b40f0678d4437941dcb6e8cfa0aec2a78b0a00925388a200792cd1357c0cb46525a77719eead15eac651146f05f18c740f0674d301249518965275d2d6a81e,0x914d090692ad9e5a4e34a26f6ad2ada59b43dd25e34bf683485db7a1096c6de00926987834643b78075e8dfc58810469630406e37fc51c8ade41aac402215e9cd182e11a231aa38563413c1a22eca4a38b1d475bc3d16c600924e7068496ca00f869949615d854f774710dea19954652594cf802496609cb600d01b78e6a88b9,0xbe7ca4be05c9b7a5b773e152beee8c5302c8f13a50a7fc56afcb2ba545d91cc2eff2baef9cd2dff51165ba552b373e09f994dfe908595df415db7ef3f8ace0b9311416478e96ce72cab3e22c31271153908d188cec6b3b8ca9f418e3c6a6474a3b11dd8ca9c48434d2236526f1edeb1a2019415f1cb1ed8d1cc01248240d0856,0x14e7314571bca051286666158fd8763550b6dd305e71c0158cbe5b2737cae94015882c8f1d2d92c94732b79e29cca37a05845b1d47345258b2e]) (by decide+kernel)
def stopd9_10:=stops 40 [0x26b196e32d41fb8127078e11103dd1823c40c8891925246c8b12c2046a1220837205888162a659848b0203368586040d15062c080aaa658810809fc02bfc93b23c4a88d12923620a558ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 1566 2226 [0xf05e4f445154b6051d491868e5b880128892c660f4451d0282f54d8ca393cb4963381e0b9d8c3998165b1542f397b15412e8e750dcb006822a82c37c42beb7de29e5a00924c5e305cec62109e3f61573c5426ff0c67a67b25a0a2c61d02ab178a837cb51bea20c0c0074814963aacc4bc5a8ac3001d21b8c114ccea16385765e,0xa9d37a23c165b1d17ff3d95452eb532d1142f1141733187d679a7a93f9413e37ca2be2a028bfc8c7cea132582c8f1d2d92f9f340037114be1003714fa7c5572d18d32733d3c861119e69c9fca09d3e6f89d5ca1c0a00c04bce38de09caa4eedc3a0f43c4632cf8d2b180249a91e6a33d19f8d246be3e78bd1184963307a21088,0xbe33a1bcca121953e6f89d5cac69cfc69d6c61c08125e73fa307462f30bd346c634010c94dc6ae323f4730e96c42e585d7e6091444ea6a91e0bb652591fcc420e5329cc9c68a3b4da527f4e00e04b78774de270591e15de65f728ad5f96574e72dcb53982e663313f97c3411802291dd82800f04b2fb98501e086f942abfba69,0x36d398e9401ed3804d3555139ce1bcbd068aea7013496a4ff6e551e153a73797005b251d04cecb689ec410108b816010afc854eb994033c90196e214d211a0dd47d0e8840baf6fe34274fccaaf6e346738e00ac65f2c02b14e6f955cb5fb4012491e0b2d8e9497cf7302860aa5c32280ac4c9d155cb5c3424300433c1988d0c6,0xd01b9a981eb9116ee689f044161956be359097b5bc7cca8bf192c13a746308562a51e07bce18c05b2aa28e68783f1899dd4d13dc82029416110b04a571895b59c68373087417a71e01ee38a3016c96a4fe504ecf2e009a4dc6054e1f315077e7274e08e65579746339ca53479a0b9eca4fe009a4b5398ee005629c400b64c332,0x94010c9509d4ba3d3fc7119d068afc6e0ed13e89ce016290b8066c9dfc0158ec8c2f33a465cd57e3dcf90082401d3ec3f3768292f00824064cbbfb187c335823f0332042a77db44f9220b10e7918ce278d891c788568dd1bebdf38d3e280219c51406525d4c6a3d16a205bca4e8dcd0bed1ab45004325c41a1f4b0c972a28163,0x5e23ca805622700942286108d3a73b1b98c4fc253531a7302e58c742f07c4e01aca12a88a6b0d0b820056284edb9dd68b096e28d13ec82e60b18a7e80562852daee9c7b230bd9233c6adb1a175d23efd03e04380d640158d8606232b380864b51d17451a9fd3a7e1ee12a7aa39943cbeb1e45045045003cb9c05f200ac4a0e1,0xd946b63084da73010ca17f23561e88e707d0802b14e5ba9cc772a92eb002b1480632ea8f0b61953e010cd401589d8f9c37a8e231393a30f8031900562a6371a689fc40a9d732ba267105c2c7200ac50ab35de08d06eef85dd15b415143f3f756fec67f8d5c07cc870e785189fa4155696fc460b83e44010c958472632816a73,0xa14b4f251bbcfc730e96c8f258b2ebe7c0702833b8640b936f4b6ee7c1df014164788ae802292db9456afcb2ba82d7003794eee5fe1406f26795389dd2ac9db9f5fe2701bc95210b2e7a0aedbf79fa84c06020b23c74b600c04b2cab3f1e20c8a33021536ec85a27f93059072585bae3010ca11842b0dc8c68cf81f521e3c97e,0xa6c5c80492501b494d3cd6f9bb73e02497455058dfc43aada2]) (by decide+kernel)
def stopd9_11:=stops 40 [0x192feff7e1292365fdfec2757f7fb7f708d248e12bc89f2099c1f99fdc7ef2417289d67f7dedfefdee8923bf9258bbbbfbfd92b08d6e4193248888c11e2224649491b22c42421eff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 1253 2449 [0x1998cc9fe01ac9dfd031184f453b744b1274ff00be714c8b4c00c06d2cfce02f913f288c93d14d5be0074e80d0056200da6a3782cb7e19ec41d8dda259dfcfd30563f6208e591e2a66102ca3aaf3fa47d302d4c3a5232b1a25a57810ed445a32f192c016cb302889650fbb8118d523ca2114740134b30a47ec371e2d8143ee98,0x4e3a47b40b60fba96c449b59805d143a1f0a22b341b0e81744170b589ed1457139b806610231a202d73eddb61e89c342c47918cc23718ce7e89e2058de3aaf00c66a623ca270c107c5ca3a00ac48462a65b0287ccc62770603e00944a752d948cd460b97a2b2881651dc00d64c33006d28182fb446802b1383100da4302c1727,0x6c8209fe19199a0368cb016cd48f05db04a0824e4cfcb0b8b5320291acf059c40b2c8fb682a31325802e9300321111e0b2dbb8a2be16c8f802697754c5b309f5c51c44b742827115202a2a74e3a723312cd261a8035896b30b624190f24817840bb254029944cb53d4cc3b6dd5416479be1001fc43f2c3c92edb2e1759380299,0x91f296d38e8b0a09c0a8a8c0d22a2a7c0f4349d1c655223016497ed4b1adab4a2cbc03450136c484220310e7c85944a05005925c92b48c22e2deb851274f82a03723e8b468e961568bb39aacbc2c925460a9c33f490f5cbed3802c923e43211a0457b59a01020a0b64fb451a78ed8542288172814451153a28911f296f5cdc01,0x26966837b28edb314c87f9ce149a001921acd4e7b59e0b3088a0b23c9751db69d16bb2ea83fea0b932d48f0a2c0190a0469b59a0deca3b6ea24de32a4dfcb3450236c485220390e80859663ca24e47d9c681067b70204917c16d1f7163951890060a3e61db5b19ba116a242cb2316b88b69a3a91f059b941232a86736980bfb2,0x6a3ece39af8230bffb0a6447c0a5b7701514e747232047927460e66cb0bcc23ddf8dd0b65a891a5882f1ac8f5ca3a60b8a05154c228938837da0269545a3b2da05b7d3774cd140c890c40b34db2d45418828b51f45b004d2050ae874b4a9c552d981a611b98cd96805b668c75a30dc8f9cc0f9ced0f444c013491e145802e940,0x238904b4ae3a8df0e3263a4b2da27aa7be319dfea1427c6af464b133415d2a78f814c652d03fe5c78661679d9185fd1444cb69d385742889c66b7c44782f5d14d6fd4b6523e2111e0b3744b2a23e184523c1606e087414f8c9ff4e31ec73634cc2c7cdc11829461e88b65303fc40fe3102de4]) (by decide+kernel)
def stopd9_12:=stops 40 [0x2122206b846a65c8702346c51d9c7f08d76547beefe11a166afb811a4ee87920ec69d91823c40d146894902757f587d846d85dcb9c7f9c8fbe013920848881ae81aa82b6bfbc47f70c9511a11244ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 1024 2595 [0x4a3da32591f6c28270a274e27552d9b430f4e12ca5e4a30e46348d2751e408f4462311f425acd020512f0b7085a441d372a004d29c285553022e38d43d7c3a8e335b1148f059bba1e8aa47c48c105a279467309802e928e850f4f65b2a08c147e851ce8c740134a35f54f7c233987a21be1c60fd3505a078c627e130064252dc,0x6327a2111f059be2e109543707fa2319b8cb6628e83fc47b05d0afd7f40ff5b23f9196c49f057f58676034a3b1f040c380b788fe116d37c06810a9d463398daede88160ff2d9b82316a2111fa82cb64d983a2be4796e3561e88016c8e8212111f303ff446be9e23a8e94dca23645fa3f523c806aa88bb59881645c2dd2169900,0xa73004d36cb6a030b1cf0c8c67e306d1988d6922d7b1bf8c8b1d08c04d29d3a8fb1197233147be3f51ff8e3e00b64896802e9235a009a4a16c46e76d8ffd4d141c890e440d205c042d42047b49b6f3281a06892d83fd8342b7c30323f02334e8ea37d18e846052da8fc608c5b28d21b691db533416f923da7302318b5cd6f88c,0xd1bcb51d40b44ff05845b2d4400ba4d5108a09d0032129982d940a06c70a60b65a858e60068250400b671cca0c303da41652f4282b1bca227fd428628644ff7500361b782b39511e4b75628ae2704eeea15ca2b5afd92d3092768444d0591e4b33eeed6c8c685d1351f2580269a91e668c5802e9c804d2cc40e382e1216a9255,0x23c164b755f008b25058df513a27978a271153a2889465a3311a27188d466e33b1ad51803a152db7737716815d96172900742159d388a0b23d54aa0e0e38b16d0651da90482d4ea90db4d4b57c01d09503b0ca37c725ba55515be3a99e5aa86632fc66f2e8c82e425a88c4792ca3a2f205965968c3d111e18a47a71bd38b0b2d,0x298c31bf83c24718144479476a2c18a463e8ce21bc960b0571c422b1820592c8fa8b0aa2006c25969bd11e0b25ba03612b3ba54de14d41928ca00e9550591e81738e803615519cd2c01b0e14a4d028eab2dc1731a841918c52c946239980acf5114441e]) (by decide+kernel)
def stopd9_13:=stops 40 [0x7df009c90424440d74ec8c17f7f778bf865dc3452a2344448c93c25246c813abfbfdbfbacb08d170d844fb0d11bd844f70cbbb089ea1a271b0811a0903df1fe723ef80208de4ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 991 2682 [0x325491e7a8ef505c981e644a8b4249682c8f2596ddc036105e23f2005d25b4b98a63c00d84a91237cbd2f151059d601b095204a8f254712a3495184c32a2ce868e0c946478613c602e93249a3016ca68d3c7ae3db1e11514403c8273551e0b9c88a7f351be030a8924bb0ce715c92db4e6f6ae6ae30c5c60587a3391f51d0586,0xc84a9f3aa3b88e72654f110032123c165b77470bf6c713b840b23e60a9d3809abfb2a7098a9b254d123ca992378b29da5435dc54c139952e4a9626116c7444b249a82a54990e8b2a50e02e928bf6d4d5311e3a1aa00d846f2e0591f525ba0269b65a3773a5aea3e4b004d3523c241a2eda40269660174720ba0fb03308edb0a9,0x9655618e6116c4130aab27e8ef38c0174955455f26e95526a62a88ec8c2d5e3d3d1d31550426b00ba4b60a4868154e475526e02eb2083d1d11ccc00ba443b873abf600ba4aa62223c16009a5dc5529409dc06425521c5519a98aa222ee8aa0bf78f4f474105509278b618545a0321925a055011d929b4c0ba8d426de88963a00,0xa613309f82024b604d27a609653a88aa126a98b600c86a7b0ab831c455b90064222ad889156a4740a9c2aa47cda630ab424d3d311e0bd74559905fdcab2220566102c8f1df7912cab121e9830c60b23c158fa631560474c3b88a95288ffb2d8124d1dc55794afbb8227f9b63b6e8155c59d02e2a0dc17aafe5569d532b63bc23,0x1b0987d0ac725631d74f444b1d0ac525621aa0c12f4d05d843d10b47ab6aa009444eaa92cc56192b0889d45b4f4c8630ac122b856012afce2af8d42af4bb80549117ed15cabb21e4b455c12ac497a0f48f2d5aeea85fb6387e330fa22af08ae1331cc1022009a42aec98455d11d25ea22aa09aa62d802e9a9ee3923b41015724,0x7159c40a9d254c123f00d85446009a4c06e2a48d4e60821c03211dcac9285857cabf22b923349bda532a94803212a7c954440acd23a0b11cc1032055f10f4c4782f5cbd158816478ee2b30d4772af49596474c23d82e62aa8987730152c443a5651a91fc56492f47715f262058de3aaf022b208e92e5521111f5058e93c3e880,0x6428acc215a66a15884ac02156840aaf25571511980da85691405da405d256892b40959e]) (by decide+kernel)
def stopd9_14:=stops 40 [0x6c59e8d0799fed82756f20909e22902d91fe723ef804e482122206ba06aa0ada06468bff85ee92feff613ab11a0bd588c020bb41f681a9ac44ed0d0deac5fdfeb7fbfeb858bfb4ffa196b13fd89cdf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_14:stopL9 stopd9_14:=stopg9 (stoph 1149 261 [0xa885f359856a152c74ae9215d04ae725731c57292b90857191f4c8e657112b84cb2b808edbcf856f9c15bc4321056e9456e16780bd0a2b6c9ccada256c9b609412b50cb2b60d4422b5c815ac4571a05c931205e8515aa45767501272056a1765e0ac52560905c9aca596c9702ee25434c8c2c5e3c965b2a4cd4e655729da5034,0x9257d102be495f04457b966eec20be695ec659b95ea474995217cd24d0926648b32220e0a1eec8f10470c2382937026b228412d89104960849042095e8517cd449812bcc95e46a620dcdbaa82c8f370b6e99f0420cb0af12ce15e0432315de59817a9457710be695da4aec36ccf95a86595d66a21126440bd4a1125c4571a2b,0x89362b62c5893fc5db2c5496284cfcb2c4c93fcb1238b112092bc87415bc5319113fc9790556909bd26e6449a91d165881561779308c2a9b0913fc964de902bb095b24dcb0f2161c4b0d258610b0b258510b0925841458392c18a1160a4b04258192aaca0b0225f34b01258012bfc95fc4afd257e12bec84d6450836c48832c1,0x83a23c491c38a19748a145059212c8c8e92604b22224490bc0c730cc92e205ec42588e657712ba895b64ad538c8ccd4b2a9a4782ed96424b20267e5858f9672c7888b1d20b23edea849c1679d20dccbc58e1670460170937210725998b1b3523c2c688bb658c92c6099f9751085527f8905b40b0aed26e15b47162e41069783f,0x59d7322c988ae147c6a5b27188160c4ddd0f4417911d07b898265a58292bd885711e73fc1165665d9a1d2ca896524291a47ca6332cbd0b0425709044ff0dca55221d4cd165056111f26f8a9fe593945781372b78e52c9be20841789a84ca57258192bd485701c22a9b1c2c98db2c94d4458e930338b53ff16f4bcb60aa691684,0xe7988d1cc2318458612b989fa1ba0593fc9659a90dcb2d25b05cb34260a468878a259991d305ee40b11222596646a47cb0b257b90ae53aa22c7888116144ae42be86e816148d258fa3385236a0b25816125985719c230af8ac2c209fa3a170d046a98b64ffa858393f474a27259890aa696604b2f262cb8965a6df312cb2c259,0x5db2c3c95f442ba4f30aa6cb978b3535116626a6455792ab894a849bf2916784b3b23c591c44832f1143ce1228881e40be485e64aa696744b39259c12cdc8162e4b132cf3fc2e1a4df9c4cb4a542161c4af9257892bac815d07995be4ad821e019751116a420ecdb901a4c17c12c7cd46f2c70963a40b3624b1161a4af8215c,0x96864cf2d0885a090f455312764c3aad4b0f42d00859e9040cc0455b3a5c787a15606a6c2ac90f8b85f663c6f027a48167e476d882cf89aa47b7967a4bc964ea1274c94205d3545964b5325fbc5b111e0b611d160916504a113ae37ed7c48b217a04c8826263dbcc8ce97fb60b69258e82cbe3f0827f86466682fa32caa6d48f,0x5a89316a042d3c87a202d38882d348b20558ab312f169842d2c96944b4925a41d5164aa168e65820373127c4c3311157492c14425a3133c93c25a292d109883c34d02cc2a8e96c4accf828865]) (by decide+kernel)
def stopd9_15:=stops 40 [0xa88d1112325ffc525bdad549137c13c83f50d834417491a27ba48d103a65fd24ff391f7c0364cbd0e3609b43ef05de3ff2410b786aa7640f726cc11c6c4e68d1a4afe2b68196f687fb6a4ef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_15:stopL9 stopd9_15:=stopg9 (stoph 993 2898 [0x71c3713f396a15dc05e05c9cb29ccb5102cb64b772a983d39cc22d82c8f05614422d4c2e4d176f20e74b5d47c43a4b41886da228edb560600554c7398c3a4782d11fa86e47d4dceaa5b581754d05fe4a0b2c7a74eb5b50b195b45d1e51b54168221468b1b508abc55817f1308164788e7a188560f790bce8d0a369a291e5258b,0x1a430325154550591e24918ca3571cb40b810805c8c1a66ada68a73165b028ecb29cca2ce790c7716d08328b5a3ab336d352ea6860817d9346ad0604423c594405143c0d09689c0a64de6e30f6088a3531c7833191588824610c048fa73816a21d0591e0ac8f4e1ce05a98b64782e386e5e9ce22d92c7415862873814c5b1bc1,0x29a7a0b1da8ac7d016c20b047e32d80ba8a3f9a6f1d3c47cb97019c1a74e108d5c61c8f4468bb50c6268c15c66450a2c8c3d92731946ea38f066522b21048e21821447986a4316061497818de6b11a678da7b734e6ca30f4c254d478b2d8147659714965a9a033786210e96d228c97532b05a672d138e91d34b1e0cc84563209,0x1d17a8369860c459554b7c4219e496d325fb29ccb621bca3a2e39874b602e391e3a81562ad4b28845a9816aa4ffc6db48f320c48cd11476dab0c14d44805e1d27f8ad3b3a39940a22d82d15ac7a591eb9b5da8b26b196c160ad3aa890203719e3f6d33091e440af90578950b11fb514cb416d7f40b23c551d576cc4b1d23c175,0x30294cbd058de132582ea254c3d938c5510de1e82c103341159c8be1210a687a34a3c10bcd1cb4f8a0b2d4da185c50a905c5b60509319d2d1876ca2d57134d61a09dd2ca8d23c6d623339159889b24490218392d4370939a5a8aea223e2465e82e391e2f25a985fef16c4479474594e65deece8a3a2f5ba856f40ccca496e9ed,0x1509814565e85e4791e0ba9b0cd275e05418aa223ea7b362681]) (by decide+kernel)
def stopd9_16:=stops 40 [0x1810b45127f00aff25fe22be1aa9d97f60afbc40c8d1920a686a42fe88df647ea89de0d541927ba3b681f9932737422f065093f86f0b78a397dfb87f9fdfb9189fdfe8639fd27c7d9c8fbe0103553b207ba30a4ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_16:stopL9 stopd9_16:=stopg9 (stoph 1253 2985 [0x28608c401a33cd0a141b5c8cd4456a226d1124481841d0ccc6274e2b519f8c445a238d384dd1ea2342e602e0458b30c40d06f79b4da1a73ed29d0647988c6f391998c0a9e82ea2147e11ec67c478bdcc20594755e8e6c1baa0c23edfa96c0a0bd73728fa1344862465609dc8b785e2fb8cf51bc41ba90c172b1aa96c0a0bd737,0x14f6c0b1c48334d53547496a3dbc66d22b6141f4186928edb0c08b9332d67db1edeecb0c30c723dbd57688b64b665acfb5d154241a82b5336d685b1ede9d389246582e44c0808d6e4cc359e6990db2466c22b59136c892449602e4417131e378aa3a5b1233e0b8997823dbe5bacfb73e609aa72c30928b6aa312f8ce6478b414,0x81e338ce27bff396a4782cb63a6ff9684ef1cf96764d47019c23e92fd860381e338ce0466f22b892fe7e12ca20728bb19c0f2d9401a4fb3bfcb4e9bca2c373952769539792ad421acf35a36ecee36d915bcebe2e1881403c90a1076c171faa21086a68da478db4466e22b711370b7892865861e44041a1096ed1ede249996187,0xd685e867322b91c0ce12a71be58897532a7a391e3a886fa8eca7328de738e96c6f168419512d1d4556a585673205e886b3316a4782eda733f2c11396a9e8e264da88b751d8159cc5559b81647d496e82412d3b4d1bca4c01908ea67aa3b29dfc433a39f6a79bd10339152c45108905d8ce0798b537ff7f0a8a7395192313eb65,0x19c4515e032588a3782d0cd532d3bf9457524f0e833a43c541885512d2c017ca51cf65a8531519002f9c07b38cea45743ce00be6a4782cb6051d9602f94504504510301a0ae79600d64a2a82c8f3233badbb01f49500be406823c611c6ca19d08ae679cded228e80c9976625802f910c0a6008d273107a3b40b231451c915aa8,0x9a9acf58b70cee457a3ae24b103122388d03445d94847525b79444794c741a125304c672816a4b1d3bf8c3c6a21186180a4b2da278a77f3034044202a4ee1953a4610142ee0c8c79133204810e8bd35956cb0971aaa369aede33b115dca71254818891446819f2ecbd10aec47419e284545a92c1653bf85402f9c9c0a37803c9,0x5f172803291df2a714b13fc5670664b0172981124bb0bc6f282f53c36e0bc67c29fe29df89e22dca6b7f827f2e38dea1942d8608bc60513edce6e336403599660e51aa8c4b6316568c63507b737a017c861e348e3a419e08af67092e50626526f19cc0690bb0c3782e384ce60d1930075311f52587a0b10ea63919f8f12f1348,0x18ace04c402e578d96796d77e6342f2bf8cfc467d22be1a884505d57cdfff2c0670bb2882fd5fd2067b3ffca]) (by decide+kernel)
def stopd9_17:=stops 40 [0x4440f74608f1031fed2a27ed075a482689be8d1f0b44686349a27da3446689f24d0fa51a13b476f269013f8057f9206aa764788191a2246b4224f41a191448d096a2468ba512607f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_17:stopL9 stopd9_17:=stopg9 (stoph 1222 3094 [0x7643fca0b9423264b2d48f058e92d08b41abde6b3418a928edb1f4f79a8a27ea6c64e596c74cc65b854afbba314c0b23c019097210b9345b25bb53db6a19ec89f84cb64b2f1982a2a417177fa7462f78c77d656cb7eda00ca4b15b879023c791c788ef8d00467f22be91374a7f2c4e0329b15a5dfe14595df13ba5b654ff7fcb,0xcca035910b5417292c01a094550591eceaa3a5b179785623d801acfc8d01a08f2247202868222c094271db71a51260862e4a6a7187c2d593fb71b525d48c473411a78c3232006b3f13705f5fc68122c0117006b24782cb6051d96539972b67b7c74b60854a36fc80dccad36fc0d1d1655618b10f81b1cc518c1bc97ae0763299,0x763c94b46f1046c230e6e230f74d4fb9b1c2608632997a21088f059f7b41dc11465335c672884fc61f24b028e8fa7dcd4513f09889652d9f8cd1cfb5a0b064c5b371a08cb73144fc960505854035949c0a378ce4cc22594bd98bdbcdf9db93f28b0448315c0a6258de0bc0f5d0e8623299792ed461f334427e0f813004113319,0x96a2fe9a2a82d9e3c551d17b600c04e7517f83c241e03511440f09078098e67ba980180c714339aff6717380b97545fe527f33ca9fd86b1e508ce34391a188b0e50b83c241e02539811615fe5a98a05f6b9c71bd0b472832a7d11d70508102ec79223919068322c31171264818c1d0c9c68017ce78c01ac81a2d2b1a4623719a,0xb6475399fb68c32d8203e62330ea70bccc228e92f1c6edb53002692dd4f60ce03614de270591e62ad2c01b0c78d7401a094316c7443c730a1884753d96cb2d3547e4e00ba4751afaa7b29cce6ce1cf2f539944f0bf8ac0f8afef0d12460c11c0a7400d04314c5a8bff9e39e385ae0fe9a3ca910d104171268f301d320e910180,0x245b85c06b20341085c2ec79623929068b22c4917126c818d901ac802f9239a2a82d9e3c551d17b600d0401ac89c1d290b2401a0916d0216c8138ce4662594e62229a00d04463003e925a51cf64782ea6c3451d7aa19eda888fa9ee39874b63e88d78f1d1655618d1308164788e6510acd4618a33b5edc2662e18c9d523c1600,0x1d398c1243df23d388a469ae378272d90bc51af8a731d07ccc7116d246216308e83e448f28141653989f1500d04a8a9d47373a0411e2742109fd87a378d949a860c0f251ace9f230e9927f658fc810b171101db43bb1af8410ba418109cca36f1162c806384391981f127e3261805e3e585e868c22c5117a9bd91f2f212a88a6,0x1a094ad1596c85f2868d3af9c560fa9a0c171086f059cc763213a92e607d0d06478845b]) (by decide+kernel)
def stopd9_18:=stops 40 [0x30a44fd1fc30b2a3df6ff98aff2410b7f64607f8678b7b819f6e0648bfb819f6e065c81e23f860d15bde0cc10ee60ad422207ba3047881aa2116868f8ea2343fb511a3f9a88d664739a8ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_18:stopL9 stopd9_18:=stopg9 (stoph 1330 1682 [0xa327499384c9b2917504c55e145131c221888f3247982394132740dadb3798bfcc9a264c99643093260864b91664b1cf0c95264a174c9336cc923cd7fcb42104f3c4bfc961795fd3a04de62e97f92d05f5fc043afcc91264811717f99e64793238991a452ce6a38a5ea19186585e479916417105e50e617f1581f15d0bfc39cb,0xcbd19525080ca824c017c82c8f1d2d802f9c07e2a04de71d9610c25dc730e96ea25af1e3a2cca72af786c7321223c97ae064791582465313132580269a91e194a45db1d4026966b7969948476dd45523cca3208ca227344c258e991c40f83be0328482c8f005d26501c842e4d16c96e87a250ce6132d92cc8d261064f9aa3278,0x6d0cd3746eead8f1bc421d3196850a5add9aaede08642232a482c98193e4565e85e2058de4ba88c9e22b84ce646b443a5b25d45523ccb32043194659139a32a088996c0cb124b32748e87a202d316cca0264e125c266581398816657925865714232b497a22599584cb999565026a23c3c0caa35112c1647994c75d0e864d915,0x61d28c098c74262591e0b02718ebba65e9319784cbb265d1a865c9319195655cc72261d10bea22d7c422574810ca417523c97b935dc8447865c14215b32d8a74bd09bc36c178004a2e8bee6d8f2d93d2496e83474582c9bd191adad4c5ee3c6f1191916ccb7284e9bb37d980cb6393a2116c8f49d465a956a5d4c83632a96dfa,0x3338999a511f36d757333094c64cbe25e1116518174ccb219944cc9221d09d432b09831e4a30ec9917d87d9786517824165aa9316584742710a33209831d4a331c9917d67da2f0484f51164ee923e22f56fd9895e20b219c888f942351b7b5066312f77726fb3314866218f99864cc2266093300997e7185731e08197c40bc22,0x644a282805c2580e0595fdddb9a6749a98165b23cce82673933f2cce6219ca45cce4267192599c44ce124d0ce185731e88197c4bc4260a31218ce0220274c82c8f09c62066f90bdd3378866e9337088119b65066d103364866c1335c866b12f0c84ef14165849c422257c810d041647ccd52e99a84cd3219a4519a24cd026679,0xd0423796c3dc57a8de0b33e899b475cdcd033511aa3a681123ed9a024c1a00433fc99fc4cfd267e110233ec819f4455112c240869260c67c914ff1614644a2825dd9033e099ee4cf62ecb33d4867a14679933c899e24cf02677944ff3633b8ab8793a84cbe25e2116518933b4ba6761c675933a8881744d08118f64164ff114,0xf026711333899804bc522ca352ec723ccfd267594157c428d09b98cba237093eda17adb1a1e82e3f1a2040d0f21a1c6a1a1a4d0822343096d3799f84cef26751338494c843334997e4d0b31e59692af494664a2923b924d32e48dc04fc6d06ddb6b4d0a2834248834208fa2422d91e67d9336ceb87a1be341c8031934189a0a4,0x63f933c492cccf266091bc28d8ba68f934788b3474868e1346ca0079268d142342481a0840cad218fc4d1921a3044165c4a2a27be4b190345c82c6fa09aeed4d034589ef9a2a45ea803c951c4e9a085bc9a31f498784bed24b2face040ccf7c962210d4474590ca6987ed6d0d1428d132689134448de687141ef9b6bab98f84c,0x694910834809a244d1128406879307a4788c812233c899c64cd0219844bcc7420b28dce34a0a026ae640111a4e4d262479a3c459a4a4d2421a4665bb83488e34849a4046f1600a85dc8cdfaeae]) (by decide+kernel)
def stopd9_19:=stops 40 [0x3ef6ff7ef30c11c6046a8d0e9b046828d058d821f287190e2e3fce47df0081aabf8adbc5bda195788e26134c17180c1a34d788d1a7bc4682ad1c45e27f9c8fbe00326618fe186ed1dfbbf8614bf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_19:stopL9 stopd9_19:=stopg9 (stoph 1335 2616 [0x934e89a724bc7216b0522cc0e060e634d38269b90591e20b97432f269b1034d49a687234cca6f34c8e468e134549a624d3023a8d0a383414995c4c8238c3d22cbee21a5e4d2e24b463a934b496ae42cbce86a3c0d46a05b9ad0d2c23a6db44163832e26909344c9a56411a1e423c319e64ce426689466192f5734a8978c4595d,0x1e4b7a32160683958d4a261d15f5b147a30fca2fc086a4903cbe32ce67f12599b84cc9247a02afc85b6398dc1a90728a1a6a39e62ccbb3abb459d3833021e88c6a118f35188de2cd4526a210d4332ddc69113450c70cf426729334899884058503508bb1f8d4126a0134fc9a7c4121068310d3d28d0a350c3e217de4d3c269d,0xf0cc8c79abe45b78b34d48694935789aba4d5c26ad935689ab2434709ab04d1126ab934409aac4d0321aaa4d5426a990d52268190d5126a81353c9a9c4cff267a933b099cc4a9d253410cdd266993328998a4b5931e59892b009743353486a61060627332f0eaed16788830706626a1a6863cd2826345886a590074868a9768,0x294aa19604320c9882517e2451c279a6b365d7d6b98db705a4002512d893e441a28339219c13590d4c6bb51ac64c9cd6abe8160a3f680d1d004a25b3588a14b5619a905e2f4419b9d52d80251560b97a0b1dd52d86b09d5318d6022004a219b11f4131c82f069b11f4468012599bc4ccb247e0ac1216dae78cbd22d5da2cf957,0x2d9ae84966b991d161a8450de68f12f44531925e88f4c6478bed1ba6b9135c4aa8ee2267382cbc2d9ae06a632149ade45d17e4440b23f2a8e96d0ee0baf61adc4743353810844034b620f416897835b487a1ad84d012af98d6b2379ad441621d51e8165b96a5ddf3a6b4996846b411100d108b620d012538c1660d6728d6626b,0xc11bcd7626bb90360482cd652738e2107a2b23ea550479ad8432e0bb6f1b0051afe40d7e2235dc88b61a04501afa496642923c32770d7c23a6bb7019e935ecaa981541688f3408861f4c254c5c33c31e5b35e892cd7923a2c35e09ccd7725b112cbf228321d16e6b7019d935d8c70bf328106ab5396da62e19d135d49ef803c9,0xe14068a506c591d03423ee398c5b11a5c7b789d3628868865d45503432478de4b0d08bbaa158a4d6c5a536e2e19f90c6b91259ace4e6478b0586c4936208681904056212d4361ceaed1690a033e26c0135ec86c3136149b084d8321a0663cd71258b935b4d08d1acc6a73c2651108b66c11312e394db78a9a02d1935fc91e6b,0x80d44c8627fc4ee189d6803510d069a4d3ff4c2d8942441e21a610d289b2a43e0351351a1ff1541647fbdb1d03650a14b0f86907ded9b266a236489b224172fd482345a392d8e20d2c862d890e87c2986c8131b1e405a83531b1c4d8d21ff02fd098d8c21ee1a6d1ca68ada0d24bb51bcb5a38775c43798b5a35118b647b3a82,0x9080319368c9b4440d04351bcb66d09f73dfa8de5bd737c6d01551dc09803210582dd4339b4ea7b367cd4464410064264617a3f2a88b66cf1427506907dd436749b38517ee6a20c5b1d44b2981b3659cc6cd129ec82e591e0b934e860b61833da9c86a751b3269a960845301036609b2e7003212fd8d4b6530d96387d19a32c8,0xbfa38db338db2256312978e271a031132dae2b407926d89166d81e95a2d31b62511107c876a434f26d7923cdae26d693478d4400f245e57919bf5f19124bf924b36b080b6f406e7bf8cc6b8cd1d36ac80b6f565e1a7136a8a166d490da826d3936989b4a401888de20bf824cd9c26cb9418335a38eda66c893634db0f81a6936,0xdb82859b6e436d89b6a4d1a28db43ad8de1966719144]) (by decide+kernel)
def stopd9_20:=stops 40 [0xd1a586aa349b21aa8d09c86aa349ae1aa998a3f884fe21ffd83553f71f0d1f3f6473b272a34f27d91a12b471dec9fc01be1efc90ac40ab84d5055e0a9c3c18fe015fe4bf86b9bec03551c6022681063fb00f757dc60162ef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_20:stopL9 stopd9_20:=stopg9 (stoph 1107 848 [0x60f716bdfbbdb5101b826a4b32209b80509d44b49f736fca40836ec9b724da5260f4b63a8e65332a988343df311e1b7c45982ff09336f492cbbda10f4599b78476d87c28246dd9c90bebaa886fb6ee048ac7252f949bc69922d39b625191080876c4b1e6dd136e49ef88bfb26ce93660a104b9921e49b244d8e36c3f8a5acd6f,0x36bc9b544da421b8e4be425d51316384da026cd944fa92f2686e3144099763cd91cd4b78d3445aa350d9626c99e66c81133c894842a108463183d108f7c17ae637c3a1b424d1e268213df3714a323710b7d3a9af8a088ff70db42ad3d11683474370cde0da9efaa96d1b76562d7697fa79cf71df5e0dc43d9a62e5b76b34dc22,0xb57cb65e4d23c166ea925bb8dd4273374c96c44b3748a0c87459ba2701ac9c6e8132c73a0278c34dcf3523c176c4089752cc1084e41ac1f66e711db623734b3e399b984166b72ea5e8d4090225d0b313a6e590d5ccbb66e51d8c739351e96ddc5e4d10ec101b9243720ba379a0e4370c9b7e72b81ae97935479b74435d886dc1,0xc8c2f47abe20d3998ddd2852c3e1af12de8f4b61b098e23987c301bb84318836a6376ca7a5b0d7ce8e37ac20dda21bb24b605d598e21dcba0d6c9bb04d95e4db7ae0688d2828dd42379ba04a7f26e69c54f93728d4e63059d50987a61da96c178dd822b81b89b476a4782f170349a375c92ea237588edbc06b46e06a592c1ce2,0xcc42fc1b193428a0de5220de431c4845b23f5ea1bec138e62f8687a641e96c87f32e0bddf0d378c8be2ffc8aa0b23f2a98b78de2351d0d78e0552dd444b354ba5a379bc24172c8f57c9e74ba5a5b052eea3780aba968c6ef9a98be1b52d983d3188642ff882be2591182487e2cc2d894c4423206c44360388351bbc50b221f4e,0x22d989fe22fa6e0bc4e9bd2436932c57515f0f44610d1d2e56aa894739c57afd4b95a044090591e4b0da0bb8d0823a1bc84d4226851313696d05471331e74c79af83652208ff7106e5e8816626d2deb88dc44c4aa47bab5c0d40b136db02684cf9c36437034164792cbff23b6c87d38d42286f37a097a2259bce48f5ae87459b,0x8f39ee3b81bec496600117bc9b6cb4883206fa91d2204d3036c353dd3d112c74bd23c44b37d0a0c87459be6701b598e207423cc6037c89aa3a610d31149802447b23e3a610d37c4d4c6001d1e6f814237bc8b37b89bda63e4b418434444111e7c91f0425280da8fb37b09bd65d0da082be4786f51565e88963a210827b02cc,0xa399204af26ba2a82fdfdf117936a5b2d3]) (by decide+kernel)
def stopd9_21:=stops 40 [0x80a040a136a1637c0071a35d0800aba380232341de8106403d238015234a12410010146820509b50b1fe00423efdc2fcfefdc22c0d98171025e3f8088af87182290ebe1e0466382b300d588ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_21:stopL9 stopd9_21:=stopg9 (stoph 1254 3570 [0x34e6de0ec85d824f7349ec4421a65e1b898f2d88dfe24b37f48e8b0f4ca9b535b171887c5c37031e379bf84966fd91d1606a3520c4792cdfa22fb36ba2d8d2059964b5325fbc5b111e6fc91d1618c5b0f48f1d46fc1a6a5a12e8c09a166a625392fe1e1b790db8c796c74df724b171fa3ea27bda5b28cf1c7739c40b1bc755e,0xa2462876a0d8c81ba08d3c45c9227010428283793ed0de50ed8f3233bade8f3818a13a06ea7d86316c39db1c43a7029d1e869d22e4141bc1975115fb5762d102551109c81bb90dd8c78de2a8e96ce0421c066581ba93808c7ec70094241c0060d6e52d5d93706ff9440a1760dcc469b22e39137c8950706e448f329bf239f9b3,0xc6836d7adc99bb537ad69c2a4e142709938488f4063c6e923501173089c244ac221590ee886fa6a378956442a21dc90df081ccd8f38449c204e0f27071b6073343d3276ed8da9869f22e51c1f170decc7886f11c1a49670611db616ad0e0b224705147049a15a9bc8f10a4ba1bd12c1a83820a0c19be59c0e4a19b1f5f37ae6b,0x110240888c220443922189c4e4c401920089802049cc43b00a122354020488088520710939d45920c80158802193898e00193918e2527121418ab6a0056271193888bb67379000ac44ed0401920089c425731e888ce35191a888b9a4cff580da4e660588e20270f907670f1005a270e938709c364e1a27134e19270c1385c9c2,0x138b49c4440382203410f4d08b4e2f22006b24b4f442a8ec584190036913cc2006d22c242b8cd0036938b89c5a7339b0e27286a5200ac5540124bb302cc716138ac9c54438a4ae7b237fc82591822a9a358d0240b3f381026a012047a3221a90800c9e68381204090240d45505b3c78aa3a00c9b67141a92c380200924803240,0xa4239e143539173c8032410b4e0e14fb01f4811a6a2a82d9e3c551d0064db005f308b438d89c6a41d38d0870070352d7ada7199845a462122289c5c4e232738708401f480469312c47191398808222e591e0ba76596c9e1ec6a0208ba71892224e0bd0d4c45ce2838332c962008235007d261ab6bdad967179399c6048c32444,0xc5211186dce2527380419a8de61d11c7e4e3e21c7a79a1202108b23d20210804c9e11a52c38f08ed40264804212da331aa8c74e3a38e61c764222c98e24218010887a3b2d9c74401f0803a91d23c38e48b0f47699a38e09cc41e88e3324b0f4766006835005f2238dc9cf2380086571862a5a00fa46a9a046939f601f4811a47,0x27251392487125d81024e482723944782dbd1d94c6f23cbd1db7d459d2d82d2ce4639e96938f74e4522c88f34c38731c6f0e0122164798e67221231884471a67131001f08ee1e88e4023a1e8eca62006325b2f476655009c2002a102a1a21ea693362234b3170e1881064015082ce4324b39089c824cfdb0311a98c390096c08,0x1201024e1327321e647e48e6338e623a5c3984a3980a472a1e602b1470910e5f2239789cba4472e1396c9cb44e592b5c65335639609cae4e56272a9d1fb674695bb7206ed0deada7241391c9ca847a9261abc8d5c45d12273110c881c81207c9ca640493cc07a521ca44e512dfce50272791aa09c9c4e4d2271139309c96442e,0x369470a9039ec9cf44aa39e49cf05dc7cd9cdb5b37754d39a88d6248ac2009248f39dc9cec4e75273a139cc9ce44e713cf012071c284e70273790e6e27369a852b4e6c2735939eb8e6a27241391c8f544435810019280e4481024e603d3939a4a8f39a08d564e67284e42733110c09cca438d200924e482723900a]) (by decide+kernel)
def stopd9_22:=stops 10 [0x38d3a20aba4640ef40834f48a91410090df]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_22:stopL9 stopd9_22:=stopg9 (stoph 564 905 [0x9d1a4e85274213a0ced83b43a3088604e674593a289cf04e6b272b139548f58473f20d6645d320964443321ca10e4ce42d470b13a249d1043a1c9d0c6a1a9c4e81273e93a149d084e832b9cbe939534e82263cd3a048175e4e802479cfe42b38873f145249d8634e7d2b2a6861eac8e7c41ac88ba470962507245239f09cc2bb,0x13a7c8733a78885c6fc6a38609d3a4e9c21d364e9a208d50263a649d304e8d273e939ea8e79272b91eb48e8041ad08ba87706896644342072c439538634c1da746902ec49d2e5479d2c4ad0274a9c525932a69cfa43a509d264399d24438d38961d1a70c698e172748902e0491e1d204b39254613a3c86353c983a38e3cd3a38,0x75693ab09d56518334eaa274d13a18976a4c59b93aa49d50514924c99a1cda51cb25d8f5e47423ef8d6c45d6350ea727531e675291388896a40e60cbc70c942d1c35449d324e98274713a04d7073610e582ec7ae23a0906b522ea91712d081cb930e0e3cd3a9099534e81205c193a8ca8f3a8895204ea138b37260ed3a388750,0x699334eaa28ec2259c93b04949643b009d7e4ebe275e903af0f33aec9d7444e438bc1a1d6e7066982b4e1b275c90356491eceb60ad0eb838a34eb8275b93acc9d6451b104d5328eb6256812a309d6a70601aac9cceb42072d1c1cc9b78e1a23ba875813aa89d664eb227be6a910dc339334eb12628d3ac0a8f3abc86c190eae2,0x4b721ce1c35b8e1d2901d8a4ec4275c13ac08176c6388772e07364dd838a34eca264cd3ac0e0d5e2764923d60ad3ae09d904a9027639c56713b18d4e63541d6d1c386a66ad58ec527621dc1a75b90eaa206c490d5526aa13a6c9d0e6a8e7a2737139709cb647b023a1906b722eb91712d881cd1c19a60ad3adc81b0a4ec33b35,0x63b48a120e9d274492b4ca2934a0e7028e5f390dda46b922ee1139c89705073a5be3ced2276c10d5e21dae4360ca3b5897064ed525d793b50a17307a52eccbda7699059c3c4ed2276910ed126c2935649da043558876792ec497024ece274e13a208641d9a47a72733b309d964e7b273790e5e272e98f06b822ed90]) (by decide+kernel)
def stop_d_9:=((((stopd9_0++stopd9_1)++(stopd9_2++(stopd9_3++stopd9_4)))++((stopd9_5++(stopd9_6++stopd9_7))++(stopd9_8++(stopd9_9++stopd9_10))))++(((stopd9_11++(stopd9_12++stopd9_13))++(stopd9_14++(stopd9_15++stopd9_16)))++((stopd9_17++(stopd9_18++stopd9_19))++(stopd9_20++(stopd9_21++stopd9_22)))))
theorem stop_l_9:stopL9 stop_d_9:=(LA (LA (LA (LA stopl9_0 stopl9_1) (LA stopl9_2 (LA stopl9_3 stopl9_4))) (LA (LA stopl9_5 (LA stopl9_6 stopl9_7)) (LA stopl9_8 (LA stopl9_9 stopl9_10)))) (LA (LA (LA stopl9_11 (LA stopl9_12 stopl9_13)) (LA stopl9_14 (LA stopl9_15 stopl9_16))) (LA (LA stopl9_17 (LA stopl9_18 stopl9_19)) (LA stopl9_20 (LA stopl9_21 stopl9_22)))))
def stop_x_9:=toC256 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:890=stop_d_9.length:=by decide+kernel
abbrev stopL10:=LevelN true stop_T 10
theorem stopg10 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 9 167 167 890 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_9 Wp hs=true):stopL10 Wp:=levelStep_fast (nl:=890) (nx:=stop_x_9) hs stop_cfg stop_l_9 stop_n_9 rfl h
def stopd10_0:=stops 40 [0x720204401ae03547601ee18015b0f00601a22a068110643c0a41b009d0b058011a09010f04005282809f41a1f009880a70100c01262807c02bc027f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl10_0:stopL10 stopd10_0:=stopg10 (stoph 1996 170 [0xd27e69cd16a74e9dd2a74519449c351a47953ac8f3e50a9c4e270a9d3a71153a749c4504e9d3e7cc71e48d3958d4f51bca09c4f1e9d3a7979f2d38ea4650a9d27453994969f14451bd391e5c54732a796e95f469e3cf942a71389c4e274e9d27454e9d3a74e2288a9d3a74e62333197275fe9d3eff2a74e9e3ca9d3a74f9f2a7,0x9f27c9d3a7c9cc54e62a74f9f9b1e48c856867b4d06a753da513a96d282713c799f4e43b539acd2be8dd2854fcd3a60d288a24ad2a723f18a64e9f156468bcd3a44d2a74e9d38574a9c9c650b73e50a9d270a3e882e2a74e9cc839da5315394185cfc28c8e6950b64f51bca90545d1eb3e525c614271b6d3ba50a9d274511449,0x68f28d835bd3a7cf944e9c0a270a051385109d388a20b52d464f34c069c0dc9435296a7c9c6f299f4f7634e4e3539c0d4e96b45c79509cc51bd14c62d1a31722a740549d153e05a2ba523d0c6e7e389d388731fd8cbf6e7d0968de54e9d3c7942a749c287a142a0bcca9d3a71db68a3288a3791e55d1a7cf942a749d14451274,0xd515153a7f9a5454e274e232d8ecc662c1a58b4e669eed4e5ac0b73e51f768be3296e34e052d5a9cf66a74e5a9f9b06d2c795176460b8b917997276f2ba51138d288775a47953a7cf9515228549d2745c9dcd6a749d388a0b23110ad219a5cb4ca6a18d1546a7755a9f3eb632a74e4334a9cc56953a0ed2a7549a56fa9915d28,0x88a054e81ae8d08a9c035319514bc6623331916b64c62ed1944d0c668cb34cf95d96e434a15389c4e274e142a74e9d3918c271948ca9d3e4f51bca142a713a78f4e153d871034f46d23971e18fbc64bb49b699ad411a272d559aabb5826b3cd67da09f3e56f1b6d05ae327cb15f96953c795d286134825a51f3691e54e9f3e82,0xc6bcc610ed44c34b0698ad375a78b5136a2ad525ac03536ad745b2e176c30d4f46b53d46f282713c7aa8f8476d4c71a313a702e7d3bb4d9650a9d274511449d3a4e93a4e9d3a7511d38ea462e31889e6994d3b9ad5347c5a9e636944f2cb4a09c4f1e53b1963c72232d4cfc06d74a15389d3a905b8a9d4a0d0a37953e0a9c8f2,0x4b6376c9cd4e938de9ce469f0c69ca36a8f4e19f2cbcd16502a711538de513961928c2854e9d1c78e30a9c2aa854151863a8f7c8c9d6a2b9a633436da15f8699f1382e3d436ab6d639ad2b5c76cb8a5b1c2918c946de3c31f98fd46054e37a80d561ac5b5a26b88d781b073626694cfc7942a71389d27422a74e9634d1a78e7,0xa450b93e4f8c14c3c82337c8cbd694c27450451a7314826a7c6134a1acdb75a73b6e26a84d589adebf35966b92d781b0134991a2733f2e7e69445027192a3df1a2c1a58b442f6d64dae335dd6bfed9730b514b75ade9d3948d385cfc7944e0513850289c4e228c6f1dc8c87693cd2fda1a0d3a1a1fad05a1ac035b36b94d7b1b,0x4e0068311a5b1cc8f8c68856950d359a74b4a93a5919674654e93956d2a73ada5c3da9536ff6a7cd5adac5b63da76b7ed7c9b04b62b6c96d9e5b46b4a9f3e5a8da9d1520b8b93e322e0c46d233120dc68b4f46e415a99b72c0d601b99c6b68d79daff36206941353ddcd297f34ac611e31389ca96a7d918de270cf96456cb2a2,0xb98e7469d39aed3b9a274f56308a6a09e697ed401a80b4c9bb442c6d1ff699f282c8f72db0ab66f6bb58340a05105eb4ec6a4e378efb6126db299f8f929b35b6946d58d416a8a8a9d786ad4622d9a1eed4a2b4565ac335a66e709aed360d6c48d919a550df0f2b696a37a98c374627139a0d4e4a348f13867cb36b65a0b54545,0x13e7cb37b6dcfcda75b6436de6c71c31172d0cd6a4b9a229e6bb6fb46fd0ca9ccfc7944e9051143f18c63204762336c620e569ccd459a93b529cd15e6aeed18a6887cdb05b63c6c7adb73bb6976d82db61a9d271bd3998c8f4e65353a6ad13867cb2db4594454eb4d697153a75a2b4a8a9c4f8c81a41e868454142921928c431,0x968a6dba69b5c36e46df2d2a2ec8dc832dfdab430b6eaa51ec8dc31efed2b9a6735bc2d9b2345fdbbfb5da68df5bb55f0d29b1b5176fadb0c4378d146f2895342db45da5a99f909ae951562a2e461ecde313e288a270bc793a743f8f4e8fdc789b6976dc79b52469bed4e9d466e561baf35686b28dd9dae1b5e16b7c2ad919b5,0xf6a88d585a3794cfc7c5cd911b38b6926d60db35b7d370e6a0bb5878c863731e58916e295a6234e46e3fda2c0dc6709af834d66b561cdb0f996a7dcda5e3093189e3d3a7ad4e94b4b533f2a35d450a800d069b185c5a8de5e3061189d0883684bb4b669acd487b54069f4d4e9d6169c3359e68d835de6bfad8f8c5b3136a27cf,0x6ca0d9f5b4f36bc6db2dc19b8d346f90edc73633b5a6fb4cfc7c20d1658e188c33469d381dcd4e82b5246a92d599a37bf0d299f8f8cdb24b6766d2edad5b6936ff6e26d28c1846338467f8cab688235236a90d595ac734675ae436336c92d9d9b4bb6b56da4dbfdb89b48f2d78e2c67334d7699f6f821a2c3d13462704e80351,0x9e317c79a30a06859b4f26a16d4a9aa7b56c68e034741aff363a]) (by decide+kernel)
def stopd10_1:=stops 3 [0x9c1ef807f]
set_option maxHeartbeats 0 in
theorem stopl10_1:stopL10 stopd10_1:=stopg10 (stoph 136 232 [0x594828e412a207e92a1f46f03f9283f8220a910508826520f6c87a6507b04412220891040881e440e21e691034877243a72906c4434f2835922061102c88144409220410d14880e432e218a9c17b90b60856642962483424221191239a20311014880873e201908788804420420f218f07208364418520b210518825240fc25,0x3bb21d4900cc0862e40be485b442b5214c1020620f318f07288368418720b310520825640fe25245a47b48f682009108c88444042122101107c883c43ba21d41010748838441b220d10cbc862c40be085b242b4214b9245a20c91060882e4416210290794c7839241b320c31]) (by decide+kernel)
def stop_d_10:=(stopd10_0++stopd10_1)
theorem stop_l_10:stopL10 stop_d_10:=(LA stopl10_0 stopl10_1)
def stop_x_10:=toC256 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:43=stop_d_10.length:=by decide+kernel
def stop_d_11:=stops 1 [0x1ff]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=43) (nx:=stop_x_10) (stoph 32 170 [0x142a71389c4e274e9c4e274e9d3a7c11a7b91953a74e9d3a7]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 9837269189620217653
def wit : Circuit := ⟨[⟨.and,[5,3]⟩,⟨.and,[4,5]⟩,⟨.or,[0,2]⟩,⟨.or,[3,2]⟩,⟨.not,[9]⟩,⟨.or,[1,7]⟩,⟨.and,[0,9]⟩,⟨.or,[10,11]⟩,⟨.and,[8,13]⟩,⟨.and,[12,1]⟩,⟨.or,[6,14]⟩,⟨.and,[15,7]⟩,⟨.not,[16]⟩,⟨.or,[18,17]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 1) (p2 := 5) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127662__k14

theorem PEqualNP.Outside.V_meta_127662__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9837269189620217653 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9837269189620217653 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127662__k14.upper, PEqualNP.Outside.V_meta_127662__k14.lower⟩
