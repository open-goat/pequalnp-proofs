import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128094__k13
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
abbrev Tabs:=L u0×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.mts (t:Tabs):LN:=t.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2
abbrev q0:=Nat×Nat×Nat×L (L u0)×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,n0,_,nx):=c
 match aa82 nx (Nat.sub i n0) with | some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&kd.all (p0 · s) | none=>false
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
     match aa8 c.2.2.2.1 i with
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
 let cs:=c.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,cs,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,toC16 t.cuts,toC256 nx)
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
theorem ad0nx {R T t k nx r a b o u v hi} (_ :TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 unfold ab0nx q1 at h;dsimp only at h
 cases hn1:aa82 (toC256 nx) (Nat.sub hi t.cuts.length) with
 | none=>rw [hn1] at h;cases h
 | some sn=>
  rw [hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
  have ha:=ae.mp h0;rw [<-p2]
  exact m0 (a0 (p2 ..▸nk) (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨x,hx,rfl⟩:=mm.mp hw;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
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
    · exact m0 pm (aa6 ht'.2.1 ht'.2.2 hm.1 km hm.2)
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
def ad7 (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts
theorem mkDagCfg {u R T E t n0 bm pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 bm pn rm am P Q=true):DagCfg u R T E t n0 bm pn rm am P Q (toC16 t.cuts):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨h0,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 bm pn rm am P Q cs nx} (hs:LN) (hC:DagCfg u R T E t n0 bm pn rm am P Q cs) (hI:LevelN u T k nt) (hnx:nx=toC256 nt) (h:ab9 u T k n0 bm pn rm am P Q cs nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,epn,ebm,erm,eam,eP,eQ,ecs⟩:=hC
 subst e0 epn ebm erm eam eP eQ ecs hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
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
def g_bank:=gB [0xa0a0a0a0a0a0a0a0f000f000f000f000000aaaa0000aaaa0000aaaaaaaaaaaaaaaa0000aaaa000000000000ffff0000ff000000ff000000ffff000000000000,0xfff0fff0fff0fff00000cccc0000ccccff00ff0000000000fffff0f0f0f0f0f00000ff000000ff000f0f00000f0f0000cc00cc00cc00cc00aa00aa00aa00aa00,0xcccc0000cccc0000ff00ff000000ff00f0f0fff0f0f0fff04444cccc4444cccc22aa22aa22aa22aa00aaaaaa00aaaaaa00ff000000ff0000fffffffff0f0f0f0,0xeeeecccceeeecccc0c0c0c0c0c0c0c0c222222222222222200000000aaaaaaaafffff0f0fffff0f000ff0000ffff0000aa000000aa000000ccc0ccc0ccc0ccc0,0xfff0fff0f0f0f0f0ff005500ff005500ffffccccffffccccffffccccccccccccffff0000f0f000000000cccccccccccc0000ff00ff00ff00f0f00000f0f00000,0xff00ff0000000000000000f0f0f0f0fff0f0f0fff0f0f0f0ff0000f0ff000000aa00aa00aa00aaff00ff000f000f000000f0f0f0f0f0f00a0aaaaa0a0aaaaa,0xfff0fff0f0f0fff0ffffffff0000aaaaff00ff00cc00cc00c0c0c0c0c0c0c0c033330000333300000f0000000f0000002a2a2a2a2a2a2a2aff000000ffff0000,0xff00cc00ff00cc0000000000ff00ff00fff00000fff000008888888888888888a0a0a0a0a0a0a0a0ffff5555000000000000aaaa0a0aaaaaffff00ff00000000,0x330033003300330033ff000033ff0000ffffffff0000ff0055ff000055ff0000ff003300ff00330000000000aaaa00005500ff005500ff00f000f000f000f000,0xfcfcfcfcfcfcfcfc00000000fffff0f0aaaa00aaaaaa00aa00000a0a0a0a0a0afaf0faf0faf0faf00000f0f00000f0f0ffffffff0000cccc00000000cccccccc,0xff000f00ff000f0000cc00cc00cc00cc0a000a000a000a00ff00f000ff00f00000cccccc00ccccccffffff00ffffff000a0a00000a0a0000f0f000f0f0f000f0,0xff000000222a222a222a222aff00cc00cc00cc000c0ccccc0c0cccccfcf0fcf0fcf0fcf0000000000f0f0000ffff00000f0f0000cc00cccccc00cccc,0xffffffffcccccccc0000ffff00000000cc000000cc000000ffffff000000ff0044cccccc44ccccccff00ff0055005500ff00ff005500ff00aaaa2222aaaa2222,0xff0000000f000000ffff000055550000aa00aaaaaa00aaaa3030303030303030ffff0000333300000f0f0f0f000000003f3f00003f3f0000f000ff00f000ff00,0xffffc0c0ffffc0c0ff550000ff5500003300ff003300ff00aaaaaaaa00000000ffff333300000000aaaaaaaa0000aaaa0f00ff000f00ff000000aa000000aa00,0xffffcc00cc00cc00ffffffffffff0000ffffaaaaaaaaaaaafcfc0000fcfc0000ff000000000000000f0f0c0c0f0f0c0cfafaf0f0fafaf0f0fffff0f000000000,0xffffffffff0000002222aaaa2222aaaaffffcc00ffffcc00ffffff00ff00ff0000aa00aaaaaaaaaaa0aaa0aaa0aaa0aaaaa0aaa0aaa0aaa022aaaaaa22aaaaaa,0xffffccccff00ff00ff000000ff000f000f000f0000ff000033ff0000ff000000cc000000ffffffff0000f0f0f0f0fafaf0f0fafaffccccccffcccccc,0x3f003f003f003f00ff005500550055000000ccccffffccccff00ff000c000c00ffff0000ff0000000c000c000c000c00ffff0000cccc0000f0f0c0c0f0f0c0c0,0xa0a0aaaaa0a0aaaafcfcccccfcfcccccc0c0ccccc0c0cccc00aaaaaaaaaaaaaa0000888888888888eeaaeeaaeeaaeeaadd00dd00dd00dd00eecccccceecccccc,0xf000f0f0f0f0f0f0f0fcfcf0f0fcfcf0fff0f0f0fff0f0ff00ff000000aa0000f0f0f000f0f0f0f0f0f0f000000000f0000000f000000000ffffff00000000,0xfffff5f5f0f0f0f0ffffffffcc00cc00aaaa000000000000aaaaa0a0aaaaa0a00000cccc0c0cccccf5ff0000f5ff000000f000f000f000f0cc00ff00cc00ff00,0xffffffff0a0a0a0aeeeaeeeaeeeaeeeaf5f50000f5f50000ff00ff00f000f000ffffff0000000000ff000000ff00ff0000ff0000aaff000000aa00aaaaaa00aa,0xffff0f00ffff0f00dddd0000dddd0000ff00ff0033003300c4c4ccccc4c4ccccf0f0f0f0fffff0f0ccccc0c0ccccc0c0ff00ff00ffffff008800880088008800,0xfc00fc00fc00fc00ffffffffff00ff000000fcfc0000fcfc0a00aaaa0a00aaaa000022aa22aa22aa5f005f005f005f00cccc00cccccc00ccfcfcf0f0fcfcf0f0,0xffffffff0a000a00cccccccc00000000aa00aa000000aa000fff00000fff000000aaaaaa22aaaaaaffff2222ffff2222ff000c000c000c00fffffff0f0f0fff0,0xffff0a000a000a00fffffffff0f000000aaa0aaa0aaa0aaac0ccc0ccc0ccc0cccccc4444cccc444400ffff0000ffff00ffff0f000f000f000c00cccc0c00cccc,0xff330000ff3300000c0c00000c0c0000cccccccc4444ccccff00ff0000000f00ff00ff000000cc00f0f0faf0f0f0faf00aaaaaaa0aaaaaaa000aaaaa000aaaaa,0xa00aa000a00aa00a2aaa2aaa2aaa2aafff0fff0f0f0faf0cccccccceeeeccccffffcccc0000cccc00aa22aa22aa22aa00aa0000aaaa000000aa000000aa0000,0xfafaf0f0f0f0f0f0faf0f0f0faf0f0f0ffffaa00ffffaa00ff00ffaa0000aaaaf3f3f3f3f0f0f0f0ccff0000ccff00000f0f0f000f0f0f000000fff00000fff0,0x333f0000333f0000fff0fff0fcf0fcf0ffffffffaaaa0000ffff0000ffffcccc0f0ff0f00f0ff0f03300000033000000ffffffff0c0c0c0c0000aa00ff00ff00,0xfffff0f00000f0f0ffffffffaa00aa00000000000a0a0a0a00f000f0f0f000f0aa00aa000a000a00ffff0000cc000000fff0f0f0f0f0f0f0ffff0a0a0a0a0a0a,0xffffffff0000aa00f0f050f0f0f050f00ccccccc0cccccccf500f500f500f500ffffffff0f000f00cf00cf00cf00cf00ffff000000ff0000ffaaff00ffaaff00,0xf0f0f0f0fafafafaaa000000aaaa000044cc44cc44cc44cc0a0a000a0a0a000af0fcf0fcf0fcf0fcf0fff0fff0f0f0f088880000888800000000ffffffff0000,0xffff0c0c0c0c0c0cffff0c000c000c000000aaaaffffaaaaffffaa00aa00aa0000ff0000f0ff0000ffff0000f5f50000ffffccc0ffffccc0cc00eeaaeeaaeeaa,0xff0f0000ff0f0000aaa00000aaa000002a002a002a002a00ffff0f0f00000000aa002200aa002200f5fff5ff000000000000aa00aa00aa00ffff00000f000000,0xfff0fff00000fff0eee0ccc0eee0ccc0aaaa0a0aaaaa0a0a3333333300000000aaaaaa00aaaaaa00f3f0f3f0f3f0f3f00f000c000f000c00aa00aa00aaaaaaaa,0xff00f0fffff0f0aa00aaaa0000aaaaff00000055000000ff00ffaaff00ffaaff00ff00ffaaff00faf0faf0f0f0faf0ffff00000a0a0000ffff0a00ffff0a00,0xaa00aa000000000000000000aa00aa0000000f000f000f00fcffccccfcffcccc0a0000000a0000005f5f00005f5f0000f0faf0faf0faf0fafff00000f0f00000,0xff00330033003300cccc444444444444ff000000ffaaaaaaffff0000aa000000a0aaaaaaa0aaaaaaffff00000a000000ffffffff0f0f0000aaaaaaaa0a0a0a0a,0x55ff55ff00000000ffff55ff00000000f0f05050f0f05050f500ff00f500ff00ff00ff00cc00ff00ff00f000f000f000ffffffffccc0ccc000000c0c0c0c0c0c,0xcccc0000fff0fcf0fff0fcf033ff33ff00000000a0a00000a0a00000ff00ff00fff0fff000ccccccccccccccff00ffccff00ffcc0000aaaa00aaaaaa,0xff00ff00f000ff000000ff00ffffff00000f00000f0f0000ff00ff003300ff00fff0ccc0fff0ccc0ffff00000c0c000055ffaa0055ffaa00fff00000fcf00000,0xcfcf0000cfcf0000ffc0c0c0ffc0c0c0f0f0fffff0f0f0f0fff0f5f0fff0f5f0f0f0fafafafafafa0f000f00ff00ff00ff00fff0ff00fff0ffff00ccffff00cc,0xfff0fcf0fcf0fcf00000aa00aaaaaaaa000000000f000f00fffffffff0f0fff000000f0000000f0000cc00cccccccccccccccccc0000cccccc00cc00ffffcc00,0x22aa22aa00002a2a2a2a2a2affffaaaa0000aaaaff00aaaaff00aaaaff00fff0fff0fff00ff0fff00ff0fff0fcf00000fcf00000f3f0fff0f3f0fff0,0xa0a0a000a0a0aaa22aa22aa22aa22020a020a020a020a3f0000003f0000000f0005000f000500000aaaaa0a0aaaaa0000aaaa22aaaaaaff00dd00dd00dd00,0xaa00aa00ffffaa00ffffffff00f0f0f0ff000000fff0f0f00000ffff0000f0f0aa000a00aa000a00faf00000faf0000000aaaaaa0000aaaaf0fafafaf0fafafa,0xccccccccffffccccff00ccccff00ccccbb003300bb003300aaaa00000a0a0000ffffffff00f000f05555ffff00000000f5f0fff0f5f0fff0a2a2a2a2a2a2a2a2,0xee44ccccee44cccc55ff0000ffff0000f0f0c0c0c0c0c0c00f000f0000000f00ff00ff000f00ff000f000f000c000c000f0f0f0f0c0c0c0cffffffff33003300,0xf0f0f000f033cccccc33ccccccffffffff0a0aaaaa00ffffff00ccccccfff0fff0f0f0fcf03333cccc3333cccc22aa000022aa00000000cccceeeecccc,0xaa0a0000aa0a00005050f0f0f0f0f0f0aaaaaaaa2222222200f0f0f0f0f0f0f0aaaa22aaaaaa22aafff05550fff05550cececccccececcccffffffffa0a0a0a0,0xf0f00000ffffcccc000000000000222222222222ff00ffcc0000cccca0a0a0a0aaaaaaaa00008888ccccccccaaaa0000aa000000ff0fff0f00000000,0xeeeaccc0eeeaccc00a0aaa0a0a0aaa0aaaaa0000aaaaaaaa0000f0f0fffff0f000ff00f000ff00f0aaaa0a0a0a0a0a0aaaa0a0a0aaa0a0a0ff00ff000f000000,0xffff00000c00000000ff0000aaffaaaaaa0a0a0aaa0a0a0aaa00aa00aaaaaa00ff00ff00aa000000000a000a0f0f000affffffffaa0000000c0c8c8c0c0c8c8c,0xff0f0f00ff0f0f0f0fff0f0fffff0f0ffff0000fcfc0000ff00fc00fc00fc000000cc00ff00cc0000000c0c0f0f0c0c00ffcccc00ffccccf0f0ccccf0f0cccc,0xa00ff000a00ff00c4c4c4c4c4c4c4c400ff0000ccff0000ffffffff22222222ff00000033000000080808080808080822222a2a2a2a2a2aff00f500f500f500,0xffffff00ffff0000ff000000ff00cc0000000000aa000000a000a000a000a000ffff00fff0f000f0ff000000f0000000ffffc0c0c0c0c0c0000a000a0a0a0a0a,0xff00aaaaffaa0a0a0a0aaaaaaaaa0000a0a0f0f0f0f000ffaaff0000aaaa00000000ffffff0000aa00aaffff00aa00aa00aa00aaaaaaff0f0f0f00000000,0xff00ff00cc00cccc00cc00cccccccc0000c0c0f0f0f0f0ffffffff30303030f3f30000f3f30000f300f300f300f30000000000fcfcfcfcffffffffc0c0c0c0,0xaaaaaaaaaaaa0000aaaaaaaaa0a0a0a0aaaaa0a0a0a0a0a0ccffccccccffcccc0f000f00ffff0f0033303330333033300f0f0f0f0f0f0000fffffffff000f000,0x4c4c4c4c4c4c4c4c0ccc0ccc0ccc0cccfcccfcccfcccfcccffffffffcccc0000ffccffccffccffcc00000a0a00000a0acccccc00cccccc00000000aaaaaa00aa,0x5550fff05550fff0eeaacc00eeaacc0044eecccc44eecccc0f00af000f00af00ff00ff000a000a00ffffa0a0a0a0a0a0eeee2222eeee22220000fff0f0f0fff0,0xf2f2f2f2f2f2f2f277ff000077ff000000ff00000fff0000aa000a000a000a00ff0077007700770000f0fff000f0fff0000022aa000022aa00000a0a0f0f0a0a,0xfaf0faf0f0f0f0f050f050f050f050f00000ff0000000f00ffff0f00000000000f00afaa0f00afaaffffddddcccccccc000a000a000a000aff002200ff002200,0x22222222aaaaaaaafffff0f0f5f5f0f000ff00ff000000aaa0aa0000a0aa0000fa00f000fa00f000fff5f0f0fff5f0f0aa00aa00aa0000005500ff00ff00ff00,0xffffff00ffffcc000000ffff0000cccc0f0f0c0c0c0c0c0cfffff3f3f0f0f0f022aa22aa00000000f300ff00f300ff00ffffffff0c000c00ffffffff00aaaaaa,0xaaaaaaaa0000aa000000a0a0a0a0a0a0000f0000000f0000ffffccccfcfcccccffccccccccccccccfffff0f0fff0f0f0aa0aaa0aaa0aaa0ac0c0c0c0f0f0f0f0,0x300030003000300ffffffff33330000f3f3f0f0f3f3f0f0ffcc0000ffcc00005050f0f05050f0f00f0f0000ffff0000cccc0000ccccccccccccc0c0c0c0c0c0,0xffffcccc0c0cccccffff0000ccc00000fffffcf0fcf0fcf00000a2aaa2aaa2aa00ff00c0ffffc0c0ffffa0a0ffffa0a055ff50f055ff50f0cfcfcccccfcfcccc,0xffffcccc4444cccc44ffcccc44ffccccff00ff004400cc00ee00ccccee00ccccfdf50000fdf50000c0c0eaeac0c0eaea0a000a00ffff0a000a0a2a2a2a2a2a2a,0xc000c0f0f000c00ffcccc00cccccc00ff00ccffffcccc33ff00cc33ff00cc00008888cccc8888ff55000055550000ffff00f000f000f0eeeccccceeeccccc,0xff00f0f0fff0f0f0f0ff0000ffff00000f0c0c0c0f0c0c0c444ccccc444ccccc00f00000f0f00000ffc0ccc0ffc0ccc0cccc0000eeee00000c0c0e0e0e0e0e0e,0xcc00cccc4400cccc0a00aaaa0a0aaaaaff000000ff000f00fff000f0f0f000f0cccccccc44cccccc00aaaaaa0aaaaaaaf5ff55ff00000000a0aaa2aaa2aaa2aa,0xff000f00ff000000aaaaa0a0aaaafff50000fff5000000000a000a000a003f0033003f003300ffa0a0a0ffa0a0a0fdf0fdf0fdf0fdf0ffff000077770000,0xff00ffffff000000ff000000ff00f000aa00eeccaa00eeccaaaaaaaa00aaaaaa5f00ff005f00ff0000000000ffffaa00f0ff0000f0f0000000ff0000f0fff0f0,0xaaa00000aaa00002a2a00002a2a0000ffffffff4444ccccff44ffccff44ffccaaaa0000a0a00000aa000000ff00ff00aa222222aa2222220f0500000f050000,0x2200aa002200aa00ff303030ff303030f3ff0000f3ff000000000000aaaa00aa0000000000aaaaaaaa000000aaaaaaaaff00ff00ffaaffaaffff5555ff005500,0xfffffcfcfcfcfcfccccceeeeeeeeeeeeff00ffffcc00cccc0f0f00000c0c0000ff00ff00cc00000000cc00ccffff00cc0f0c0f0c0f0c0f0cc0c0c0c0f0f0c0c0,0xf000f0000000000ffffffff00000f00aaaa0a00aaaa0a00cfcccfcccfcccfcccc00cc00ff00ff000c000c000f000f000000ff000000cc000000aaaa8888aaaa,0xff00cc00cc00ccfff0fff0fff0f0f00aaa00aa0aaa00aa0f0000000f0f00000f0f000000000000fff0f0f0fffff0f00f000c000c000c00fcf0f0f0fcf0f0f0,0xcc000000cc00aaaaaa000000aa000f000f00ff000f00cc00cc00ff00cc0000ffffffff000000f0f00000ffff000000aa00aaa0aaa0aa00ffffff00f0f0f0,0xf0f0f0f0fcfcfcfc00ff00cc00ff00cc00000c0c00000c0cfafafafaf0f0f0f0ffff0000ffffaaaaf4f4fcfcf4f4fcfccc44cc44cc44cc44ffff0000fffff0f0,0xff0000000f0f000000aaa2aaa2aaa2aa0000eeea0e0aeeeaf0f0fcfcfcfcfcfcaaaa222222222222f0f0f0f00000f0f0cccc0c0ccccc0c0c0000000033330000,0xff00ff004400ccff000a000a000a00ffffffff0a000000aa00aaaa0a00aaaa00aaaaaaa0aaaaaa0f00aaaa0f00aaaaffff880088008800fff0fff000f0fff0,0xffffeeaaeeaaeeaa0000eeaaeeaaeeaa00ff0000f3ff0000ff0000000c000000faf0fff0f0f0fff0ff00aa000000aa00ff0055000f000500bbb03330bbb03330,0xa0a0aaaaaaaaaaaaff000f0000000f000000ccccfcfcccccffffaaaa0a0aaaaa00ff00fff0f0f0f00088888800888888ff00cc000000cc0033ffcccc33ffcccc,0xcc444444cc444444dd000000dd000000ff222222ff2222220000080808080808ffff0000aaaa0000ffff00f0f0f000f0ff005500f50055000000aa000a00aa00,0xa0a02020a0a02020a020a020a020a02ffff5555f0f05050ff00ff00f500f500ccc4ccc4ccc4ccc43b003b003b003b005f0000005f000000ffff222222222222,0xf0505050f05050500000ff00f0f0fff00000ff00f000ff00ff0fff000f0f00000a000a0a0a000a0a0f00ffff0f000f00ff0a0a0aff0a0a0afffff000f000f000,0xaa00000000000000ffffaa00ffff000050f050f0f0f0f0f0ffffaa0000000000ffff8800ffff88000f0f0f000f000f000a0aff0a0a0aff0a0a0a0a000a0a0a00,0xe4e4cccce4e4ccccff55f050ff55f05000aaccee00aaccee00fff0f000fff0f0aa00a000aa00a000ff00c000ff00c000f5fff0f0f5fff0f055ffffff00000000,0x44cccccc4444cccccc44cccc4444ccccff0f0000000000004444cccccccccccc4c4ccccc4c4cccccaf000f00af000f00ffaaff00000000000f0a0f000f0a0f00,0xaa00ff000000ff0055ff00005555000000aa00aa0aaa0aaacc00eeaacc00eeaa00f0a0f000f0a0f0f0005000f0005000ffffff55ff00ff00cc00cc88cc00cc88,0xc0c0ffc0c0c0ffc0c0ffc0c0c0ffc0c0ff555555000000008800aaaa8800aaaa0000ff00aa00ff000000cccc8888ccccffffff00ffff5500fff0fff0f5f0f5f0,0xaaaaaaaa22aa22aaf0f0fcf0f0f0fcf000000000ffffcc00ffffcc0000000000cf000000cf000000fffff0f0fcfcf0f00000fcfcfcfcfcfcff000300ff000300,0xffff3300330033000f0c00000f0c0000fcf0fcf0f0f0fcf022aa22aaaaaa22aa00cccccc0000ccccffccccccffffcccccc00cccc0000ccccccffccccffffcccc,0xff000000ff003300fff03330fff03330fff0f3f0fff0f3f000aa88aa00aa88aa5500dd005500dd00aa00aa88aa00aa88ffffcc00ff00cc00000f000c000f000c,0xccc00000ccc000000f0f0f0f0f000000ffffffff0f000000f0fcfcfcf0fcfcfcaaaa000aaaaa000a000000000f00000000000aaa0aaa0aaaff000000ffcccccc,0xffff0f003f3300003f330000fcff0000fcff0000ffff0300ffff030000aaa0aa00aaa0aa3330000033300000000ccccc000cccccfffcccccfffccccc,0xf000f0f00000f0f00f0f00000f000000ff00f0f0ff00f0f0ff00fff00000f0f000000a0aaaaa0a0a00aa0aaa00aa0aaaffffaaaafafaaaaa0f000f000f000000,0xccccccccfcfcccccaaaaaaaa0a0aaaaa0c0c0c0c0f0f0c0cffffff0000ffff000f0f000f00000000fcccccccfcccccccaaaaaaaaaa0000000f00ff000000ff00,0xf0f0000afaf0000ccccc4c4c4c4c4c4ff005f005f005f000000fff00000f0f022aa222222aa22220f0f0f0f00000f00fffff0fff0f0f0f0cccccccc0c0ccccc,0xc0c0c0ccccccccc4444444455550000ffff0000ffff00f0ffff00f0ffff00ffffff000088000000880000000000000088888888fff0f5f0f5f0f5f0,0xcc0ccc0ccc0ccc0cfffff000fffff000fcfcfcfcf0f0f0f0cccc0000ffff0000ffff3300ffff3300cc00cc000000cc0000000000cc00cc00ffff3030ffff3030,0xc0c0f0f0c0c0f0f0fdccfdccfdccfdcc00cc00cccccc00ccccccffccccccffcccccccccccccc0000cccccccc0c0c0c0cccccccccc0c0c0c0f0fff0ff00000000,0xf0f0faf0faf0faf00000aaaa222aaaaa00ff00c0ffffccc0000022aa020a22aa0e000c000e000c00000a222a000a222affffaaaaffffaaaaffff0a0affff0a0a,0xffffaa000a00aa00fefcccccfefccccc0c8c8c8c0c8c8c8cc0eaeaeac0eaeaeaffff5f5f0a0a0a0aff00ff000a0a0a0afdf00000fdf00000ff00ff000a00aa00,0x88880808888800aaaaaaa2aaaaaafff00300fff00300c0ffc0c0ffffc0c0ff00aaaa0000aaaaff00ff00f500ff00ccccccccc4c4cccc00f0fff0f0f0fff0,0x33338888bbbb8888f0ffccccf0ffcccccccc2222eeee2222f0c0c0c0f0f0c0c0c0f0c0c0f0f0c0c0ffffcc00fcf0cc0000aa22aa00aa22aa33cc00cc33cc00cc,0xff00fff0f000f0ff00ffaa0a0aaaaaf0f0ccccc0c0cccc0a000000ffff0000fffff0f000f0f0f0222aaaaa222aaaaa00ffff0033ffcc00000aaaaa020aaaaa,0xffff000022220000ffffdd00dd00dd0022ff000022ff0000ff00ff00770077007700ff007700ff00ff00ff000f0fff00fafafaf0f0f0faf000aaaaaaffffaaaa,0xaff00000aff0000ffff000affff000af5ff0000000000003b3b00003b3b0000afa0afa0afa0afa0a0ff0000a0ff0000ee22ee22ee22ee222f2f22222f2f2222,0xffffff000f0f0f00ffffff00ffff0f000f0fff000f0fff00f0fc0000f0fc00000a000a000a0a0a0a0f000f0a0f000f0afffff0f0fafaf0f00a0aff000a0aff00,0xaa0000000a0000002a0000002a00000050f0f0f050f0f0f0a0000000a0000000040ccccc040cccccfff50000f5f50000f5000000f5000000c4ccccccc4cccccc,0xaa00faf0aa00faf0faf0aa00faf0aa00aa00aa00eecceeccd5ff0000d5ff0000eac0eac0eac0eac0aa000000ffff00000000cccc44cccccc00ffaa0000ffaa00,0xf0fa0000f0fa0000aa000000aa00aa00aa00ffffaa00aa0055ff0000f5ff0000aa00aa00faf0faf0ff00f000ff0000000a000a00aa00aa00faf0faf0aa00aa00,0xf0faf0f0f0faf0f00f0a000a0f0a000a00aa00aaf0faf0fa00aaf0fa00aaf0faf0fa00aaf0fa00aac0eac0eac0eac0ea00a0f0f000a0f0f0f0500000f0500000,0x5a5af0f05a5af0f0ff44ffcc4444ccccaaaa000000aa0000f4f4ccccf4f4cccc00000000ffaaff004040c0c0f0f0f0f0fbfbf3f3f0f0f0f04444cccceeeecccc,0xaaaa000022220000aaaa0000eeeeccccaaee00ccaaee00cceaeac0c0eaeac0c0ffffff005555ff00ffffff005500ff00ffffffff5500ff0055aaff0055aaff00,0xff00550000000000000000000a0a0000eecccccceeeecccc0000aaaaaa00aaaa4444cccc44cccccccceecccceeeeccccffaaff00aaaa0000ffff000000f00000,0xaaaacccceeee0000aaaaff00ffaacc00cc00eeaaeeaaff000000ffaa00000f0f00000505000000ffaaff0000000000000000ff005500ffffffffff005500,0xff000000ff00aa00fafa0000f0f00000bbbb000033330000faf0faf0fafafafaf0faf0fafafafafacc008888cc0088885f5f0000555500000000aaaaf0f0fafa,0xc0ff0000c0ff000080aa80aa80aa80aa00002a2a00002a2a002a002a002a002a2a002a2a2a002a2a002a2a2a002a2a2affffff00555555000088aaaa0088aaaa,0xa8a8a8a8a8a802aaaaaa02aaaaaaff00ff0003000300c0c0eaeaeaeaeaeaffc0ffc0c0c0c0c08080aaaa8080aaaaffffc0c0f0f0c0c0aaaa8080aaaa8080,0x20a020a020a020a000008a8a8a8a8a8afc30fc30fc30fc3030ff000030ff0000f3000000f30000000c0000000c000000ffff0000f3f300000cff00000cff0000,0xff0000ffffcc00020aaaaa020aaaaa22aa22aa000022aaffff22aa22aa22aa020a22aa020a22aaff00ff00220022002200ff002200ff00ffff22aaffff22aa,0xc0f00000c0f0000aaaa22aa22aa22aaaaaa8800880088000000880088008800ffff000033ff00000000cccc00cccccc00ffffff0000cc00aaaa8800aaaa8800,0x8888aaaa8888fff0fcf0f0f0f0f000aa22aaaaaaaaaaf0ffc0ccf0ffc0cc0000aaaa2222aaaaccccf0f0ccccf0f0000088aa88aa88aaffff000033000000,0xff00ff003300000000ff00ff000000ccffff3333cccc0000ff0033000f000300ff003300cc000000ff00ffcccc00cccc0f0003000f000300fff0fff0f0f0f3f0,0xff00f033ff30f0ff00f000cc00c000f0fff0ffc0ccc0ccf0ff0000f3ff0000fff0fff0ccc0ccc0ffffff00cc00ff0000ffccff0000ccccffff3333ff003300,0xfffffffff00000000f0f0c000f0f0c003f333f330f000f0000ff0000ccffccccaaaa0000aaaa888800aa00aa88aa88aa00ff000000cc0000f0f0fff0f0f0fcf0,0xc0f0c0c0c0f0c0cffffffff0a00aaaafffff0ff00000000f0ff0f00f0ff0f00f3fff3ff00000000ffff0c00ffff0c005f5500005f55000000f000f0ffff00f0,0xa00aa000a00aa0a0aaa000a0aaa00aaaa0a000a000a00f0f0f0f0fff0f0f0f3f0f0f0f3f0f0f000ffffff00000f00ffff0f00ffff0000ffffffff0c00cccc,0xfffff0f00f0f0000f0f0ccccfcfcccccf0f0aaaafafaaaaa0f00f0f00f00f0f0f0ff00fff0f00000fff0ff00f0f000000a0aa0a00a0aa0a0a0aa00aaa0aa00aa,0xaaaa0000aaaa0a0afffffffffff0f0f0cccfcccccccfcccc5f0055005f00550022aaa2aa22aaa2aaff00f000fffff0f0fffff0f0ff00f000ff00ff00fffffff0,0xaaaa0000aaaa000f0fff0f0000ff003f3f00003333000000ff0000000f000022aa22aaa2aaa2aaff5500005f550000ff00fffff000f0f0ffffff00f0f0f000,0xfff0f0f0c0ccccccc0ccccccffffffff00ccccccccc0c0c0ccc0c0c0ffffffffcc000000eeaaaaaaeeaaaaaa00aaaaaa0000000000a0a0a000a0a0a0,0xfff0fff0f0f000f00f0f0f0000000f000f000f000f0f0f00aaaaaa00aa00aa00aaaaaa00aaaa0000f0fffff0f0fffff0aa0000aaaa0000aa000f0f00000f0f00,0xcc000000cccc00000000cccccc00ccccff00ff00ffff0000003300003333000000cc0000cccc0000fffffff0fffff0f0222a222a2a2a2a2affffffffcc00cccc,0xffff00005f5f0000fcfcf4f4f4f4f4f4ffff0000dddd0000c0c0e0e0e0e0e0e0f0f0f8f8f8f8f8f800f0f0f00000f0f0f0000000f0f000003300000033330000,0xaa88aa88aa88aa0f0f00003f3f0000ff0000000000ff000000ff00ff00000000cc88cc88cc88cc0c0c8c8c8c8c8c8cfcfcdcdcdcdcdcdcc0c0c8c8c8c8c8c8,0x8800cccc8800cccc0000faf00000faf0bb330000bb3300000a0a00000a0a0a0aff000a00ff000a000000888800008888333300003f3f000000aa0aaa0aaa0aaa,0xffff0000ff000a0a0000aaaa0000bbbb333300000000b0b03030b0b03030ffff00aaffff00aa0f0f000a0f0f000afffff0f0ffff0000aa00aa0022002200,0x30f030f030f030f0dd550000dd550000f2faf2faf2faf2faffff303030303030ff000c00ff000c0000fcfcfc00fcfcfcfc000000fc00000044444444cccccccc,0xc0c00000f0f000033330000ffff0000f0f03030f0f03030ff00ff000000330000ff33ff00000000ff00cc00000000000f0f000c0f0f000c0000cc00cc00cc00,0x303000003030000ff00ff000000f000cc000c00cc000c0033333030333330302a222a222a222a2200000000ff0f0000ff333333ff000000cc000000ff000000,0xcc00cc000c000c00fff0f0f0ff0000000f000000ff0000000c0c0c0cccccccccf0f0f0f0fff0fff0f0f0ffff00000000ff0fff00ff0fff002a2a22222a2a2222,0xf0f0f0f0f000f00cccccccccc00cc00aaaaaaaaaa00aa00aaa0aaa0a0a0a0a0fcf0fcfcfcf0fcfcfffffffff0f000f0a0a0aaa0a0a0aaa0c0c0c0c0cccccccc,0xcecececececececef333f000f333f000f5f5c4c4f5f5c4c408cc08cc08cc08cccccc0c0c0c0c0c0c3333303030303030f0f0303030303030f0f0505050505050,0x50505050505050503333222233332222dcdcdcdcdcdcdcdc00220022002200222200220022002200aaaa8888aaaa88888a8a8a8a8a8a8a8aff0aff0aff0aff0a,0xffffff000a00ff00f5f5ccccc4c4ccccfffff0f0faf0f0f00000ccccc4cccccc0000aaaaa0aaaaaaffff00ff0a000000ffff0e0e0e0e0e0eff00aeaaaeaaaeaa,0x55ff0000aa00000055ffcccc44cccccc55ffffffaa0000005af0f0f05af0f0f0ffff55ff0a000000f00a0a0af00a0a0a00ff0000f5f50000ff0000000a0a0000,0xff0aff00ff0aff00ff0a5f00ff0a5f000ff00cc004400ccff00cc004400cc00f4ffccccf4ffcccce4eecccce4eecccc000a000a0f0a000a0fa5f0f00fa5f0f0,0xff0022aaff0022aaf3ccccccf3ccccccffffff000c000c00fffff0f0fcf0f0f00000aaaaa2aaaaaaff00000000aaaaaafff0faf0f0f0faf000ffaaffff005500,0xff00ff007700ff00f3f0ccc0f3f0ccc0aaaaa2aaa2aaa2aaffff0000fcf00000a0a0a2aaa2aaa2aacc00eeaace0aeeaa00ff000022ff22aaff000000ffaa22aa,0xffffff00c0ccc00e0aeeea0e0aeeeaffff0f000c000c00000aaaaa222aaaaaff00dd005500dd00fff0fcf0f0f0fcf000aa22aaaaaa22aaff00cccc3300cccc,0xff0f00f0ff0f0000f00f00f0ff0f0f0ff00000f000000333ccccc333ccccc03303330033033300cc0ccc00cc0ccc000f0fff00ff0fff0eec0ccc0eec0ccc0,0xf0fffff0f0f0fff0ff55555500aaaaaaf05a5a5af05a5a5affffaa000a000a00aa00aaaa0a0aaaaa00fffffffff0f0f0ff005f0055005f000f00f0f00f0ff0f0,0xdd00dd00dd00fff0f0f0f0f0fff00ff0f0f00f0ff0f033cccccc3333ccccf00ff0f00f0ff0f0cc33cccc3333cccc000ffff00f0ff0f0ff000000ff000a00,0xff0022ffff2222fff02220fff02220ff000000ff888888ff00000077000000ff00ff88000088880000fc00fc00fc000000ff005500ff000c0ccccc0404cccc,0xffff0a0000000000ffffc4c4c4c4c4c4ffc4c4c4ffc4c4c43b0000003b00000000ff00a0ffffa0a02f0022002f00220000ff0000ddff0000ff002200ffff2222,0xffff55550a0a0000f5ff00ff00000000faf0fff0faf0fff0ff00ff0a00000a0aff0aff000a0a0000fffff500f500f5000a00ffff0a000a0000000000f5ff0000,0xff00f500ff000000ccccc4c4cccc00ff0000f5ff0000ff00ffff0a000a0affff00ff0a0a000affffff000a0a0a0000ffffff000a0a0aff0000000a000000,0xa0a0a000a000a00f5ff0000f5f5000000000000ff0a0a0af5fd0000f5fd00000000ff000a0aff0aff000000ff0a0a0a0000ff000a00ff00ff000000f5000000,0xf5ffffff000000004ccccccc4cccccccffff55ffaa00000055ffffff0000aa00faf000f0faf000f00a00faf00a00faf0faf050f0faf050f05af05af05af05af0,0xffffaa000000aa00aa00ffffaa000000aa000000faf0f0f055fff0f055fff0f0eac0c0c0eac0c0c050f0f0f0f0f0f0f0faf0f0f0f0f0f0f044cccccccccccccc,0xaa000000eecc0000aa008000aa008000eac00000eac00000ffff00ffaa00000000ffffff0000aa0055ff55ffaa00aa0055ff0000f5fff0f0d5ffc0c0d5ffc0c0,0xaa000000faf00000aa000000aa000a00aa000000af0f0000aa00a000aa000000faf00000aa0000002a0022002a002200aa000000aa00880055ff0000ddff0000,0xff550000fff5f0f0ffffffff00a0f0f00c8ccccc0c8ccccc3f1500003f150000ffd5c0c0ffd5c0c000faf0fa00faf0fa0f0f0a000a000a00aa000000aa00a000,0xff44ccccff44cccc00aa00aaffaa00aa0faa00aa0faa00aaf0aa00aaf0aa00aaff550000ff55f050ff550000ff55cc44ff55c040ff55c040ff5500000f050000,0xaaaaff000000ff005555ffffaaaa000055ffffff5500ff005500ff00f5f0fff000aaff0000aaff00ffaaff005500ff00ff55ffffaa00000000fa00f0fafaf0f0,0x4444ccccc4c4ccccaa000000fa00f000f500ff005500ff00fa00f000aa00000044c4cccc44c4ccccaa000000ee00cc00ea00c000ea00c000ff00ffffaa000000,0xff0f5f0f00000000ffffffff00f0a0f00ccc8ccc0ccc8ccc3f0015003f001500ffc0d5c0ffc0d5c0aaaaf0f0fafaf0f05500ff0005000f005500ff00f500ff00,0xffffff0000aaaaff00550000005500ff005500ffff5500ffff5500ff00550000f0a0f0f0f0f0f0fff0f5f0f0f0f0f000cc88ccccccccccff005500fff0f5f0,0xfff00000f5f00000ff00ffcc5500ddccf0ff0000faff00000000aa00ff00aa00fffffafaf0f0fafacc00aaaacc00aaaafffffffff0f0fafaff00ffff0000aaaa,0xffffd5d500000000ff00d500ff00d500ffd50000ffd50000ff00ff00aaaaffaa00ff000055550000ffffcc00dd55cc00ccffcccceeffcccc00ff00f0aaffa0f0,0x8080aaaaaaaaaaaa7f0055007f005500ff00c000ffffc0c000aa2aaa00aa2aaa2a00aaaa2a00aaaa80aaaaaa80aaaaaa7f5500007f550000ffff2a2a2a2a2a2a,0xfffffc00fc00fc003f3f2a2a2a2a2a2affc0c0c0ffffc0c0aa808080aa8080800000aaaa2a2aaaaa00ff00003fff00003f0000003f3f0000003f00003f3f0000,0xffffff000c0c0cff00ff0c00000c0cff0cff000c0c0000f3f3ccccf3f3cccc0c000c00ffff0c0000ff0000fcff000000fffcff0000fcfcff00fffc0000fcfc,0xa2aaaaaaa2aaaaaa0000ff00f300ff000000ccccc0c0cccc0000ff0000000c00ffffff00ffff0c00ff00ffff0c000c0cffff00ff0c0c000cffffff000c0c0c00,0xffff22aaffff22aa000000000f0f020a0f0f020af0f020a0f0f020a02f002f002f002f000000aaaa8a8aaaaa00ff0030ffff3030ffffffff0c000000,0x22aa22aa20a020a0f2fa22aaf2fa22aa20a020a0f0f0f0f0fdf5fdf5f0f0f0f0ffff0000dd550000dd550000ffff0000ffffdd5500000000ffffffff000022aa,0xf0f0c000c000c0033ff22aa22aa22aaffff00ffcc000000f3fff0f0f0f0f0f08800aaaaaaaaaaaaaaaa22aa0000000022aaaaaa0000000022aa22aa020a020a,0xff00ffffcc000000ffffff003300ff0000ff0000ffff330000cc00ccffcc00cc0fcc00cc0fcc00cc0f0c000c0f0c000c0a02aaaa0a02aaaa00000c000c000c00,0xf000c0f0f0c0cfff0ffc0f0f0c0c00f0033000f0033000000cccc3333cccc000000000c0c000000000000888800003300cccc3300cccc3300ff0003000f00,0xf0c0f0f0f0f0f0aa002200aaaa222200aa0022aaaa2222aaa02220aaa02220fafaf2f2f0f0f0f00000c0c0f0f0c0c0fff0ccc0f0f0c0c0ffff0c0c0f0f0c0c,0xfffffcfcf0f0fcfc00002222aaaa2222aa00aa8800008888ff00ffff0000cccc00ffffff0000ccccff00330000003300ff003300ffff3300ffff3300ff003300,0xf000ff00c000cc00ff0fff00cf0fcc000f00ffff0c00ccccfff00000fff03330000fffff000cccccfff00000ccc00000fcf0fff0f0f0fff00202aaaa0a0aaaaa,0xaaaaaaaa22aaaaaaff0055007700550000aaaaaa00aa22aafff00000fff0ccc0aa00aaaa2200aaaa00aaaaaa88aaaaaaff55000077550000f0ff0000fcff0000,0xff0000fffff000c0c0ccc0f0f0fff03f0033000f0000003f3300000f000000f3f0fff0f0f0fff0c0c0ffc0f0f0fff0f3f3fff3f0f0fff0aa000000aa888888,0xffff0f0000000f000f00ffff0f000000c3ccc3ccc3ccc3ccaa0a000aaa0a000a33f0fff033f0fff055f0fff055f0fff000000000ffffccc00000aaaa0aaaaaaa,0xa2aa22aaa2aa22aafc00ccccfc00cccc0a0a00aa0a0a00aa0a00aaaa0a000a00ffff00ff0f000000f0fff0ff0f000f00fc00cc00fc00cc00f5ff555500000000,0xaa000a0aaa000a0a00aa00a0aaaaa0a00f0fcccc0c0ccccc0f0faaaa0a0aaaaafcf0ccccfcf0cccc0f0ff0f000000000000f00f0000f00f00f00f0000f00f000,0xfffff0f00f0ff0f00000a0a0aaaaa0a0aa00aa0a00000a0aff00f0000000f000ff00f000fffff000fffff000ff00f00000ff0000fffff0f0ff000000fffff0f0,0xf0f0ffff0f0f0000ffffff00f000ff00f00fff00f00fff00ffc0ffccc0c0ccccc3c3ccccc3c3cccc0f0ff0f00000f0f0000ff0f0000ff0f00a0af0f00a0af0f0,0xff0000f0f000000000aa000a0aaa0aaa000000aa0a0a0a00cccccc0ccccccc0aaa00aaaaaa00aa00aa0aaa00aaaaaaaa0aaa000a0a0000ff00ffff0f000000,0xaaaa00aaaaaaa0aaaaaaaa00aaaa0a00aa00aaaa0a000a0aaaaa00aa0a0a000aaaaaaa000a0a0a0000aaaaaa000a0a0acccc4444c4c44444ff550000f5550000,0x55ffff0055ffff00a0ff0000aaff000000aaaaaaf0fafafaaa000000aaa0a0a0aaaa00aa0aaa00aaff0055005f00550000aaaaaa00aa0aaacc00cccc0c00cccc,0x222a2a2a222a2a2a00aa000000aaaaaa00a0a0a0f0f0f0f0fff5f5f5f0f0f0f000888888ccccccccff5f5f5f00000000ffffffff00a0a0a0ff005f00ff005f00,0xffffff00f0f0ff00aa00aaaaaa0000000000ff0000ffff0000ffff000000ff000000000000ffff00ffffffff00ffff00f0ffff00f0ffff0000f0f0f0fffff0f0,0xff000f0fff000000ff00aaaaff000000aa00aaaaaa00c0c0ccc0cccccccccfcfcccfcccccccc2a2a222a2a2a222ac4c4ccc4c4c4ccc4cececccecececcce,0xfffc0000fcfc0000ff00ff00fc00fc00333f00003f3f0000ffffccc0ffffc0c0ffff000affff0a0af0fa0000fafa0000aaaaaaaa88008888aa00aaaaffffaaaa,0xcc0ccccc0c0cccccccfcccccfcfcccccaa0aaaaa0a0aaaaa0c0f0c0c0f0f0c0caaaa000aaaaa0a0a000ccccc0c0cccccfffcccccfcfccccc0000fffc0000fcfc,0xaaaa00000000aaaa0000aaaaaaaa00000ccccccc0c0cccccfcccccccfcfccccc0aaaaaaa0a0aaaaa0f0c0c0c0f0f0c0cfaf00000fafa00002222aaaa22aaaaaa,0xffff00003f3f0000ff003f003f003f00aaaa2a2a2a2a2a2af0f0f0f0fafaf0f0f0f00000fafa000033330000bbbb000000000f0f0f0f0000f0f0fffffffff0f0,0x222222aa22aa22aacccc0000fcfc0000ccccccccc0c0ccccaaaaaaaaa0a0aaaacccc0000cfcf0000555500005f5f00000a0a8a8a8a8a8a8af0f00000fcfc0000,0xd000d000d000d00ffffffff00008888ff007700ff007700f0f0f8f8f0f0f8f8f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0ff00ff00aaaaff0022aa22aa22aaaaaa,0xddddd0d0ddddd0d02f222f222f222f22ddd0ddd0ddd0ddd0fdfdf0f0fdfdf0f000000000ffff22220f0f02020f0f020222ff22ff000000000d0d00000d0d0000,0xffffa0a0ff00a000ff00a0002222ffff2222222222ff22ff22222222ff22ff222222222222ff222222ff22222222ff222222ff22dddddd00dddddd00,0xafafa0a0afafa0a0a0a0ececa0a0ececececa0a0ececa0a0a0eca0eca0eca0ececa0eca0eca0eca0ffff0000a0a00000ff00ff00a000a000a000ff00a000ff00,0xfffff5f50000000000000000ffff0a0aa0a0ffffa0a0a0a0a0ffa0ffa0a0a0a0ffa0ffa0a0a0a0a0a0ffa0a0a0ffa0a0a0a0ffa0a0a0ffa05f5f5f005f5f5f00,0x50f0000050f0000c8c0c8c0c8c0c8c0f4fcf4fcf4fcf4fcffff44ccffff44cc000088000000880002020a0a02020a0affffffff00000a0aff00f500ff00f500,0xffff0000aa0044cc44cccccccccccccc44cccccc44cc0f0f0a000f0f0a00cccc8800cccc8800af0f0000af0f0000ffff50f0ffff50f0c4ccc4ccc4ccc4cc,0x55ff55ff50f050f0aa00aa00a000a000a000aa00a000aa00af0faa00af0faa00eeccaa00eeccaa00ffff55ffffff000088008800ccccccccffff000055ff0000,0xff550000ffffffffff5500000088cccc0088cccccc440000cc44000000000000ffff00aa33bb000033bb0000fcf4fcf4fcf4fcf455ff55ff55ff0000,0xcc44cccccc44cccc05000f0005000f00ff55ff55ff550000ffaa00aaffaa00aaff55ff55f050f0500faf00aa0faf00aa00aa00aacceecceeccee00aaccee00aa,0xfafaf0f0aaaa0000afaa0f00afaa0f00aafa00f0aafa00f0faaaf000faaaf000aa220000aa220000f5f5fffff0f0f0f0aaff00ff00000000a0f000f0a0f000f0,0xf000fa00f000fa003300bb003300bb00fcfcf4f4fcfcf4f4aaff00ffaaaa00005555ffff5500ff00aaaaff00aaaaff00aaaa0000fafaf0f05555ffff5050f0f0,0xbb00bb0033003300f0f0fafa0000aaaa00f0aafa00f0aafaf000faaaf000faaa00ccaaee00ccaaeeff00ff00ff00550000cc88cc00cc88cccc004400cc004400,0xcc00cc88cc88cc0000ff000000ffaa0f000f0005000500aaaaffaa0000ff0055000000ff000000ffaaaaaaff000000ff00aa00ff000000fa00fa00f000f000,0xf0f0000afafaaaafffff0f0555550500f000f00afaaafaafff0fff0555055500000ccccaaaaeeeecccc0000eeeeaaaa00cc00ccaaeeaaee0f0f00000f0f0a0a,0xcfcfc0c0cfcfc0c0ffff0000c0c00000ff00ff00c000c0003f3f000000000000c000ff00c000ff00003f0000003f000000000000ffffc0c000003f0000003f00,0xffff000003030000ffffffff0000fcfc0300ff000300ff0003ff000003ff0000fcfc3030fcfc3030c0c0ffffc0c0c0c0c0ffc0ffc0c0c0c03f3f3f003f3f3f00,0x5d5d00005d5d00005d005d005d005d00fcfc0000fcfcfcfcfc00fc00fcfcfcfc00fc00fcfcfcfcfcfc00fcfcfc00fcfcfcfc00fcfcfc00fcfcfcfc00fcfcfc00,0xff0c0c0cff0c0c0cff00ff00f300f3000c00ff000c00ff00ffffffff00000c0cff00f300ff00f300aaaaa2a2aaaaa2a200000000ffff0c0ca2a2aaaaa2a2aaaa,0x3030ff303030ff30cfcfcf00cfcfcf00ffff000030300000ff00ff00300030003000ff003000ff0000000000ffff3030ff003000ff003000000c0c0c000c0c0c,0xa8a0a8a0a8a0a8a0dd55dd5500000000ffffffff22aa22aad050d050d050d0503030ffff3030303030ff30ff30303030ff30ff303030303030ff303030ff3030,0xcc00fcf0cc00fcf033ff30f033ff30f0fcf0cc00fcf0cc000000000033ff000033ff000000000000f3fff0f0f3fff0f0ffffffff0000cc00030f0000030f0000,0xffccf0c0ffccf0c0cc00ffffcc00cc0033ff33ff33ff0000ccffcc00ccffcc00cc00cc00fcf0fcf033ff33ff30f030f0fcf0fcf0cc00cc00cf0fcc00cf0fcc00,0xf0300000f030000a0a8a0a8a0a8a0a855dd000055dd0000faf2faf2faf2faf2ffffffff0000ffccf0f0fffcf0f0fffcfffcf0f0fffcf0f0f0c0ffccf0c0ffcc,0xfcf00cc0fcf00cc00ccf0fc00ccf0fcff33f030ff33f030f0fc00ccf0fc00cc00000000ff330000fff3f0f0fff3f0f000000000ffff00ccaaaa0088aaaa0088,0x3300ffcc3300ffccfcfff0f0fcfff0f000000000ffff33000f0f03000f0f0300ff33ff33ff330000ffcc00ccffcc00cc00cc00ccf0fcf0fcff33ff33f030f030,0x3000f0003000f00fc00f000fc00f000a8a8a0a0a8a8a0a0dd005500dd005500f2f2fafaf2f2fafa3300ffff330033003f0f33003f0f3300ccffc0f0ccffc0f0,0xcccc0000fcfcf0f03333ffff3030f0f0fcfcf0f0cccc0000cfcc0f00cfcc0f00ccfc00f0ccfc00f03330fff03330fff0fcccf000fcccf00088aa00aa88aa00aa,0xff00ff00ffffffccff00cc00ffffcccc3333ffff33330000ccff00ffcccc00003333ffff3300ff00ffccff00cccc0000ccccff00ccccff003333ff003333ff00,0xff00ff00ff00330000000000ff003300ff00330000000000f000fc00f000fc00a0a0a8a8a0a0a8a8aaaa22220000000000aa002200aa0022fafaf2f2fafaf2f2,0xfcf0fff0fcf0fff00c000f000c000f000000ccccf0f0fcfcffff3333f0f03030f0f0fcfc0000cccc0f00cfcc0f00cfcc00f0ccfc00f0ccfcf000fcccf000fccc,0xfc00fc00f000f000dddd000055550000dd00dd005500550033ff00ff33330000ff33ff00333300003f330f003f330f00ccc0fff0ccc0fff033ff00ff00000000,0xffffff00cccccc00f0f0ffffc0c0ccccfffff0f0ccccc0c033000000ff000000ffccccccff000000cc00ff000000ff00ff00cc00ff000000fcfc0000f0f00000,0xf0f00000f0f0c0cfff0fff0f3f0f3f0ff000000ffcc00000f0f0000030300000f000f0003000300f0f0fffff0f0fcfc0000ff003300ff00ffff00ffcccc00cc,0xcccccc00000000cc0000000f0f0000cfcfccccfffff0f0333330300f000f00cfcccfccfff0fff0333033300000ff00cc00ff00fffff0f0f3f3f0f0,0x3300ff000000ff00fcfcf0f0fffff0f0ff003300ff0000000f0f03030f0f0000fffff3f3fffff0f0ffff0000cccccccc0000ff00ccccffccffffff0033333300,0xf000fffff000f000ffff0000f0000000a000aaaaa000aaaa00000000fffff000aaaaa000aaaaa0003333ff330000ff003f3f33330f0f0000ccccc0c0fffff0f0,0xaaaa00a0aaaa00a0fff0fff0fff00000ffffffff0000fff000000000fff00000fffffffffff00000555f0000555f00000000aaa00000aaa08880888088808880,0xffff0000f0ff00000000ffff00000f00aaaaa0aaaaaaa0aaffffc0ccffffc0cc0fff00f00fff00f000f00000ffff000000a0aaaa00a0aaaa00000000ffff00f0,0x55005f0055005f00f0f0fffff0f00000f0f0ff00f0f0ff00ff00ff00f00000000c00cc000c00cc000f0000000f000f00f0fff0fff0ff00000fff0f000fff0f00,0xfff0ff00000000ff000f000000000000ccc0cc00ccc0ccff00ff00ff00f00000000000ff00f000ff00f0000000000033003f0033003f0022222a2a22222a2a,0xf0f0fffff000ff00c0c0cccccccccccccfcfccccccccccccccc0ccccccc0cccc00000000ff0fff00ff0fff000000000000fff0ff0000f0f000ff00ff000000f0,0xfffff0f0f0f0ff000000ff0f0000ffff00ffffff00f0f0f0fff00000ff00f000ff000000ff00a0a0aaaa0000aaaaaaaaa0a0aaaa00000fff00ff0f0f0000,0xffccccccf0000000ff000000ff0f0f0fff000000ff000f00ff0000003f003f00330033005f005f0055005500aaaa0000aaaaa0a000cc00ccc0ccc0cc,0x222222aa222222aafafafaf0fafafaf0f0fffffff0f0f0f0cc000000cccccccccccccccc00cccccccccccccccc000000cc0c0c0ccc0c0c0cffffffff33000000,0xc0c0ccc0c0c0ccc0fcfcf0fcfcfcf0fc2222aa222222aa22aaaa00aa00000000fafaf0fafafaf0faa0a000a0a0a000a0a0a0a0aaa0a0a0aafcfcfcf0fcfcfcf0,0x8800888888008888f0f0f0f0f0f0fff00f0fff0f0000000000000000f0f0fff0f0f0fff00000000030303330303033300c0c000c0c0c000cfcfcfffcfcfcfffc,0xff33000033330000f0fcf0fcfcfcfcfcaa22aa2222222222000000aa0000aaaa0088008888888888a0aaa0a0a0aaa0a030f0303030f03030faf0fafafaf0fafa,0xf0f0fffff0f0fff0aaaa0000aaaa00aacccc0000cc0000000f0f0f000f0f00003330333030303030000c000c0c0c0c0cfffcfffcfcfcfcfcccc0ccc0c0c0c0c0,0x33ff000033330000fcf0fcf0fcfcfcfc22aa22aa222222220000aa000000aaaa8800880088888888fffff0f0f0fff0f00f0f00000f0f0f00aaaa0000aaaaaa00,0xcc00cc00cc000000cccccc00cc00cc00ccccfcfcfcfcfcfc0000c0c0c0c0c0c000ff00ffffff00000f0f000f0f0f0000aaaa00aaaaaa0000a0aaa0aaa0a0a0a0,0x5500ff0055005500fafaf0f0fafafafacccccccccc00ccccccccccccccffcccccc00cc00cccccc00ff00ff00fff0ff00ff00ff00ff33ff0000cc00cc00cccccc,0x55005500ff00ff00000000000000aaaaffffffff00aa00aaf000ff00f000f000a0a0aaaaa0a0a0a03300ff0033003300fcfcf0f0fcfcfcfc2222aaaa22222222,0x3333ffff00000000ffccff00ffccff003030f0f03030f0f0ffffffff00cc00cc00000000ffccffcc0000ffcc0000ffccffff0c0cffff0c0cffffaaaaffff0000,0xff00ff00f000f0fffffffffffff0f000000000fff0fff0ffff3333ffff0000ff00ff00ffccffccffffccccffff000033003300ff00ff00000000000000cccc,0xff00ff00ff0000ffff0000ffffff00cccccccc00cc00ccaaaaaaaa00aa00aaffffffff00ff0000000000000000ff00ffff0f0fffff0000f000f000ff00ff00,0xff0000]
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
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 3 4 5 15 s0_PM s0_QM s0_C16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in2 g_bank 12
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [31]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 3:=lowSearch s0_B s0_l_2 (by decide+kernel)

def s1_T:Nat:=0x3e3e3e3e3e3e3e3e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[1,2,3,4,5],[0,6,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,16,32]
def s1_QM:List Nat:=[1,64,0x80]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 7 8 0x1249 0x7fff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 12
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [63]
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nx:=[]) (s1h 0 4 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 4:=lowSearch s1_B s1_l_3 (by decide+kernel)

def s2_T:Nat:=0x2e2e2e2e2e2e2e2e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[1,2,3,5],[0,4,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,32]
def s2_QM:List Nat:=[1,16,64,0x80]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 15 16 0x1111 0xffff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 12
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [63]
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nx:=[]) (s2h 0 3 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 3:=lowSearch s2_B s2_l_2 (by decide+kernel)

def s3_T:Nat:=0x2efa2efa2efa2efa
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s3_B s2_B s2_L (by decide+kernel)
def s3_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000]
def s3_QM:List Nat:=[1,4,0x100,0x1000,0x4000,0x8000]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 3 63 64 0x41041041041041 0xfffffffffffffff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65541,2)) else (bif bt v 1 then (65537,2) else (1,2)))
def s3s:=Packed.states g_in4 g_bank 12
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 2 [0x40a584d4939]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=[]) (s3h 0 6 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl (by decide+kernel)
def s3_x_3:=toC256 s3_d_3
def s3_d_4:=s3s 3 [0xc00813e49b]
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nx:=s3_x_3) (s3h 3 6 [19]) s3_cfg s3_l_3 rfl (by decide+kernel)
def s3_x_4:=toC256 s3_d_4
def s3_d_5:=s3s 1 [0x7f]
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nx:=s3_x_4) (s3h 3 6 [35]) s3_cfg s3_l_4 rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 6:=lowSearch s3_B s3_l_5 (by decide+kernel)

def s4_T:Nat:=0x2c2c2c2c2c2c2c2c
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[2,3,5],[0,1,4,6,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[4,8,32]
def s4_QM:List Nat:=[1,2,16,64,0x80]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 31 32 0x421 0x7fff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 12
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [63]
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nx:=[]) (s4h 0 4 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 4:=lowSearch s4_B s4_l_3 (by decide+kernel)

def s5_T:Nat:=0xaf80af80af80af8
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s5_B s4_B s4_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[8,16,32,64,0x80,0x200,0x800]
def s5_QM:List Nat:=[1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in4 g_bank 12
def s5h:=Packed.hints s5_code
def s5_d_4:=s5s 1 [0x7f]
theorem s5_l_4:LevelN true s5_T 4 s5_d_4:=levelStep_fast (nx:=[]) (s5h 0 4 [0]) s5_cfg (LevelN_nil true s5_T 3) rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 5:=lowSearch s5_B s5_l_4 (by decide+kernel)

def s6_T:Nat:=0x2eee2eee2eee2eee
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s6_B s2_B s2_L (by decide+kernel)
def s6_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s6_QM:List Nat:=[1,16,0x100,0x1000,0x4000,0x8000]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 63 64 0x41041041041041 0xfffffffffffffff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in4 g_bank 12
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [0x7f]
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nx:=[]) (s6h 0 4 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 4:=lowSearch s6_B s6_l_3 (by decide+kernel)

def s7_T:Nat:=0xaac8aac8aac8aac8
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
def s7_Z:List SliceD:=[]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=fun _ h=>by cases h
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide+kernel)
def s7_PM:List Nat:=[8,64,0x80,0x200,0x800,0x2000,0x8000]
def s7_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x4000]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in4 g_bank 12
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [0x7f]
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nx:=[]) (s7h 0 3 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 4:=lowSearch s7_B s7_l_3 (by decide+kernel)

def s8_T:Nat:=0x8a808a808a808a8
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
def s8_Z:List SliceD:=[]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=fun _ h=>by cases h
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide+kernel)
def s8_PM:List Nat:=[8,32,0x80,0x800]
def s8_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 0 0xfff 0x1000 0x1001001001 0xffffffffffff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in4 g_bank 12
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [0x7f]
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nx:=[]) (s8h 0 3 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 4:=lowSearch s8_B s8_l_3 (by decide+kernel)

def s9_T:Nat:=0xacacacacacacacac
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
def s9_Z:List SliceD:=[]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=fun _ h=>by cases h
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[2,3,5,7],[0,1,4,6])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide+kernel)
def s9_PM:List Nat:=[4,8,32,0x80]
def s9_QM:List Nat:=[1,2,16,64]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 0 15 16 0x1111 0xffff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 12
def s9h:=Packed.hints s9_code
def s9_d_2:=s9s 1 [63]
theorem s9_l_2:LevelN true s9_T 2 s9_d_2:=levelStep_fast (nx:=[]) (s9h 0 3 [0]) s9_cfg (LevelN_nil true s9_T 1) rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 3:=lowSearch s9_B s9_l_2 (by decide+kernel)

def s10_T:Nat:=0xacaf8c80acaf8c8
def s10_R:List Nat:=[0,1,2,3,4]
def s10_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,1,17)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false):=mkSlice (w:=5) s10_B s2_B s2_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0xff000000ff0000,3,[1,0,2],false):=mkSlice (w:=16) s10_B s9_B s9_L (by decide+kernel)
theorem s10_s_2:SliceProp true s10_R s10_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s10_B s4_B s4_L (by decide+kernel)
theorem s10_s_3:SliceProp true s10_R s10_T (0x2200220022002200,3,[2,4],false):=mkSlice (w:=9) s10_B s0_B s0_L (by decide+kernel)
theorem s10_s_4:SliceProp true s10_R s10_T (0xaa00aa00aa00aa00,4,[1,2,4],false):=mkSlice (w:=9) s10_B s1_B s1_L (by decide+kernel)
theorem s10_s_5:SliceProp true s10_R s10_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s10_B s2_B s2_L (by decide+kernel)
theorem s10_s_6:SliceProp true s10_R s10_T (0xff00ff00ff00ff00,5,[0,1,2,4],false):=mkSlice (w:=8) s10_B s5_B s5_L (by decide+kernel)
theorem s10_s_7:SliceProp true s10_R s10_T (0xff00ff00ff00ff,4,[1,0,4,2],false):=mkSlice (w:=0) s10_B s7_B s7_L (by decide+kernel)
theorem s10_s_8:SliceProp true s10_R s10_T (0x2222222222222222,4,[3,4,2],false):=mkSlice (w:=1) s10_B s4_B s4_L (by decide+kernel)
theorem s10_s_9:SliceProp true s10_R s10_T (0xcccc0000cccc0000,3,[0,2,3],false):=mkSlice (w:=18) s10_B s2_B s2_L (by decide+kernel)
theorem s10_s_10:SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,6,[1,3,4,2],false):=mkSlice (w:=1) s10_B s3_B s3_L (by decide+kernel)
theorem s10_s_11:SliceProp true s10_R s10_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s10_B s2_B s2_L (by decide+kernel)
theorem s10_s_12:SliceProp true s10_R s10_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s10_B s6_B s6_L (by decide+kernel)
theorem s10_s_13:SliceProp true s10_R s10_T (0x5555555555555555,4,[2,1,3,4],false):=mkSlice (w:=0) s10_B s8_B s8_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false),(0xff000000ff0000,3,[1,0,2],false),(0x3300330033003300,4,[0,2,4],false),(0x2200220022002200,3,[2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0x5050505050505050,3,[1,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xff00ff00ff00ff,4,[1,0,4,2],false),(0x2222222222222222,4,[3,4,2],false),(0xcccc0000cccc0000,3,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,6,[1,3,4,2],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0x5555555555555555,4,[2,1,3,4],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
 · exact s10_s_2
 · exact s10_s_3
 · exact s10_s_4
 · exact s10_s_5
 · exact s10_s_6
 · exact s10_s_7
 · exact s10_s_8
 · exact s10_s_9
 · exact s10_s_10
 · exact s10_s_11
 · exact s10_s_12
 · exact s10_s_13
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[(0,1,3)]),(11,[]),(12,[]),(10,[]),(10,[(0,2,3)]),(10,[(3,2,3)]),(13,[]),(10,[(0,1,3),(1,4,0)]),(10,[(0,1,3),(0,2,3)])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[3,6,7,11,12,13,14,15,17,19,22,23,25,27],[0,1,2,4,5,8,9,10,16,18,20,21,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[8,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x400000,0x800000,0x2000000,0x8000000]
def s10_QM:List Nat:=[1,2,4,16,32,0x100,0x200,0x400,0x10000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s10_C16:=toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 19 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65540,7) else (65538,7)) else (14,6)) else (65539,5)) else (bif bt v 4 then (15,5) else (8,5))) else (bif bt v 3 then (65544,4) else (65541,4))) else (bif bt v 2 then (65542,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s10s:=Packed.states g_in5 g_bank 12
def s10h:=Packed.hints s10_code
def s10_d_4:=s10s 13 [0x4ae8bc28eb5088a7215304ab251eea8102e91edae42a2ad34f8e5aa56c3d4aca8412e934e8e79]
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nx:=[]) (s10h 2 22 [54]) s10_cfg (LevelN_nil true s10_T 3) rfl (by decide+kernel)
def s10_x_4:=toC256 s10_d_4
abbrev s10L5:=LevelN true s10_T 5
theorem s10g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s10_T 4 19 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s10_PM s10_QM s10_C16 s10_x_4 Wp hs=true):s10L5 Wp:=levelStep_fast (nx:=s10_x_4) hs s10_cfg s10_l_4 rfl h
def s10d5_0:=s10s 40 [0x8a27624b3d05497b902827a09520a9940578f751f58f6cde0810d5ab47b6761ab1ec04f8207320544bcd3e02423f95013e9651e82041b2af4b19e863c5e590120255202f42a68fb4102999252036502d686a15ebed104af52c2ad4af8e7d]
set_option maxHeartbeats 0 in
theorem s10l5_0:s10L5 s10d5_0:=s10g5 (s10h 87 22 [0x7cb9de1ccce7d3388781230a7c62c0fc4c7b017d31ec9cf8d719de1f1ba73813103e3d328111a6bc71d78bc706]) (by decide+kernel)
def s10d5_1:=s10s 6 [0xa101473f0888ecb202289f068af]
set_option maxHeartbeats 0 in
theorem s10l5_1:s10L5 s10d5_1:=s10g5 (s10h 12 32 [0x8f8e388e7df]) (by decide+kernel)
def s10_d_5:=(s10d5_0++s10d5_1)
theorem s10_l_5:s10L5 s10_d_5:=(LA s10l5_0 s10l5_1)
def s10_x_5:=toC256 s10_d_5
def s10_d_6:=s10s 15 [0xb0040a004a86c200187e1530f78204661280364027cfc73d]
set_option maxHeartbeats 0 in
theorem s10_l_6:LevelN true s10_T 6 s10_d_6:=levelStep_fast (nx:=s10_x_5) (s10h 201 22 [0x19bc3d5052c06620a028e5d685b439e60dc7350c419aaaa15d6142a2acf31cf1751019a1b7a26d6cc850be316d3d0c95d0451456afa8535220e68d3c23612a5253617f084684dfc476c3cc860ebac621103e156782f2cf1bb9e12f8d522fc44361bb08586c31]) s10_cfg s10_l_5 rfl (by decide+kernel)
def s10_x_6:=toC256 s10_d_6
def s10_d_7:=s10s 1 [0xff]
theorem s10_l_7:LevelN true s10_T 7 s10_d_7:=levelStep_fast (nx:=s10_x_6) (s10h 12 22 [0x5dddddd854f2]) s10_cfg s10_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L:LowN true s10_R s10_T 8:=lowSearch s10_B s10_l_7 (by decide+kernel)

def s11_T:Nat:=0xac00ac00ac00ac0
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s11_B s4_B s4_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[64,0x80,0x200,0x800]
def s11_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s11_C16:=toC16 s11_t.cuts
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 0xfff 0x1000 0x1001001001 0xffffffffffff s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in4 g_bank 12
def s11h:=Packed.hints s11_code
def s11_d_4:=s11s 1 [0x7f]
theorem s11_l_4:LevelN true s11_T 4 s11_d_4:=levelStep_fast (nx:=[]) (s11h 0 4 [0]) s11_cfg (LevelN_nil true s11_T 3) rfl (by decide+kernel)
theorem s11_L:LowN true s11_R s11_T 5:=lowSearch s11_B s11_l_4 (by decide+kernel)

def s12_T:Nat:=0x9898989898989898
def s12_R:List Nat:=[0,1,2]
def s12_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s12_B s0_B s0_L (by decide+kernel)
def s12_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s12_s_0
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[3,4,7],[0,1,2,5,6])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[8,16,0x80]
def s12_QM:List Nat:=[1,2,4,32,64]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 1 31 32 0x421 0x7fff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in3 g_bank 12
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [63]
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nx:=[]) (s12h 0 4 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 4:=lowSearch s12_B s12_l_3 (by decide+kernel)

def s13_T:Nat:=0x98b898b898b898b8
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s13_B s12_B s12_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[8,16,32,0x80,0x800,0x1000,0x8000]
def s13_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x2000,0x4000]
def s13_C16:=toC16 s13_t.cuts
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s13s:=Packed.states g_in4 g_bank 12
def s13h:=Packed.hints s13_code
def s13_d_4:=s13s 1 [0x7f]
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nx:=[]) (s13h 0 4 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl (by decide+kernel)
theorem s13_L:LowN true s13_R s13_T 5:=lowSearch s13_B s13_l_4 (by decide+kernel)

def s14_T:Nat:=0x98b8d8f098b8d8f0
def s14_R:List Nat:=[0,1,2,3,4]
def s14_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xff000000ff000000,4,[0,1,2],false):=mkSlice (w:=24) s14_B s12_B s12_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0xaaaa0000aaaa,3,[1,2,3],false):=mkSlice (w:=1) s14_B s9_B s9_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0xcc00cc00cc00cc,3,[0,2,4],false):=mkSlice (w:=2) s14_B s9_B s9_L (by decide+kernel)
theorem s14_s_3:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,5,[3,4,1,0],true):=mkSlice (w:=4) s14_B s11_B s11_L (by decide+kernel)
theorem s14_s_4:SliceProp true s14_R s14_T (0xff00ff00ff00ff00,5,[1,0,2,4],false):=mkSlice (w:=8) s14_B s13_B s13_L (by decide+kernel)
theorem s14_s_5:SliceProp true s14_R s14_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s14_B s13_B s13_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xff000000ff000000,4,[0,1,2],false),(0xaaaa0000aaaa,3,[1,2,3],false),(0xcc00cc00cc00cc,3,[0,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[3,4,1,0],true),(0xff00ff00ff00ff00,5,[1,0,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
 · exact s14_s_2
 · exact s14_s_3
 · exact s14_s_4
 · exact s14_s_5
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[4,5,6,7,11,12,14,15,19,20,21,23,27,28,31],[0,1,2,3,8,9,10,13,16,17,18,22,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[16,32,64,0x80,0x800,0x1000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x10000000,0x80000000]
def s14_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x2000,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000]
def s14_C16:=toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 6 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65539,4) else (65538,4)) else (65537,3)) else (2,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s14s:=Packed.states g_in5 g_bank 12
def s14h:=Packed.hints s14_code
def s14_d_5:=s14s 3 [0x5c3e40bfc3f]
theorem s14_l_5:LevelN true s14_T 5 s14_d_5:=levelStep_fast (nx:=[]) (s14h 4 9 [0x173e]) s14_cfg (LevelN_nil true s14_T 4) rfl (by decide+kernel)
def s14_x_5:=toC256 s14_d_5
def s14_d_6:=s14s 1 [0xff]
theorem s14_l_6:LevelN true s14_T 6 s14_d_6:=levelStep_fast (nx:=s14_x_5) (s14h 12 9 [0x3167243]) s14_cfg s14_l_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L:LowN true s14_R s14_T 7:=lowSearch s14_B s14_l_6 (by decide+kernel)

def s15_T:Nat:=0x2ca02ca02ca02ca
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s15_B s9_B s9_L (by decide+kernel)
theorem s15_s_1:SliceProp true s15_R s15_T (0xff00ff00ff00ff,3,[1,0,2],false):=mkSlice (w:=0) s15_B s9_B s9_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xff00ff00ff00ff,3,[1,0,2],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s15_s_0
 · exact s15_s_1
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,8,64,0x80,0x200]
def s15_QM:List Nat:=[1,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s15_C16:=toC16 s15_t.cuts
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 2 0x7ff 0x800 0x100200400801 0x7fffffffffffff s15_PM s15_QM s15_C16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s15s:=Packed.states g_in4 g_bank 12
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 2 [0xad1e39d]
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nx:=[]) (s15h 0 5 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl (by decide+kernel)
def s15_x_3:=toC256 s15_d_3
def s15_d_4:=s15s 1 [0x7f]
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nx:=s15_x_3) (s15h 3 5 [22]) s15_cfg s15_l_3 rfl (by decide+kernel)
theorem s15_L:LowN true s15_R s15_T 5:=lowSearch s15_B s15_l_4 (by decide+kernel)

def s16_T:Nat:=0xaca0aca0aca0aca
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s16_B s2_B s2_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,8,64,0x80,0x200,0x800]
def s16_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s16_C16:=toC16 s16_t.cuts
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s16_PM s16_QM s16_C16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in4 g_bank 12
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [0x7f]
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nx:=[]) (s16h 0 4 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl (by decide+kernel)
theorem s16_L:LowN true s16_R s16_T 4:=lowSearch s16_B s16_l_3 (by decide+kernel)

def s17_T:Nat:=0x88b888b888b888b8
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s17_B s2_B s2_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[8,16,32,0x80,0x800,0x8000]
def s17_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s17_C16:=toC16 s17_t.cuts
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s17_PM s17_QM s17_C16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in4 g_bank 12
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [0x7f]
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nx:=[]) (s17h 0 4 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl (by decide+kernel)
theorem s17_L:LowN true s17_R s17_T 4:=lowSearch s17_B s17_l_3 (by decide+kernel)

def s18_T:Nat:=0xaaecaaecaaecaaec
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
def s18_Z:List SliceD:=[]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=fun _ h=>by cases h
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide+kernel)
def s18_PM:List Nat:=[4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def s18_QM:List Nat:=[1,2,16,0x100,0x400,0x1000,0x4000]
def s18_C16:=toC16 s18_t.cuts
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s18_PM s18_QM s18_C16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 12
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [0x7f]
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nx:=[]) (s18h 0 3 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl (by decide+kernel)
theorem s18_L:LowN true s18_R s18_T 4:=lowSearch s18_B s18_l_3 (by decide+kernel)

def s19_T:Nat:=0xacecacecacecacec
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
def s19_Z:List SliceD:=[]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=fun _ h=>by cases h
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide+kernel)
def s19_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s19_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x4000]
def s19_C16:=toC16 s19_t.cuts
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s19_PM s19_QM s19_C16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in4 g_bank 12
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 1 [0x7f]
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nx:=[]) (s19h 0 3 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl (by decide+kernel)
theorem s19_L:LowN true s19_R s19_T 4:=lowSearch s19_B s19_l_3 (by decide+kernel)

def s20_T:Nat:=0x88aad8f888aad8f8
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,1,17)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x3333333333333333,5,[2,0,4,3],false):=mkSlice (w:=0) s20_B s15_B s15_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xff000000ff00,3,[1,2,0],false):=mkSlice (w:=8) s20_B s9_B s9_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0x33003300330033,3,[0,2,4],false):=mkSlice (w:=0) s20_B s9_B s9_L (by decide+kernel)
theorem s20_s_3:SliceProp true s20_R s20_T (0xf000f000f000f000,3,[4,0,1],true):=mkSlice (w:=12) s20_B s2_B s2_L (by decide+kernel)
theorem s20_s_4:SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,4,[4,3,0,1],true):=mkSlice (w:=4) s20_B s16_B s16_L (by decide+kernel)
theorem s20_s_5:SliceProp true s20_R s20_T (0xff00ff00ff00ff,4,[0,2,1,4],false):=mkSlice (w:=0) s20_B s18_B s18_L (by decide+kernel)
theorem s20_s_6:SliceProp true s20_R s20_T (0xff00ff00ff00ff00,4,[1,0,2,4],false):=mkSlice (w:=8) s20_B s17_B s17_L (by decide+kernel)
theorem s20_s_7:SliceProp true s20_R s20_T (0xffff0000ffff,4,[1,2,0,3],false):=mkSlice (w:=0) s20_B s19_B s19_L (by decide+kernel)
theorem s20_s_8:SliceProp true s20_R s20_T (0x3030303030303030,3,[3,4,0],true):=mkSlice (w:=4) s20_B s9_B s9_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x3333333333333333,5,[2,0,4,3],false),(0xff000000ff00,3,[1,2,0],false),(0x33003300330033,3,[0,2,4],false),(0xf000f000f000f000,3,[4,0,1],true),(0xf0f0f0f0f0f0f0f0,4,[4,3,0,1],true),(0xff00ff00ff00ff,4,[0,2,1,4],false),(0xff00ff00ff00ff00,4,[1,0,2,4],false),(0xffff0000ffff,4,[1,2,0,3],false),(0x3030303030303030,3,[3,4,0],true)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
 · exact s20_s_3
 · exact s20_s_4
 · exact s20_s_5
 · exact s20_s_6
 · exact s20_s_7
 · exact s20_s_8
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(2,0,2)]),(0,[(2,1,3)]),(8,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[3,4,5,6,7,11,12,14,15,17,19,21,23,27,31],[0,1,2,8,9,10,13,16,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[8,16,32,64,0x80,0x800,0x1000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x8000000,0x80000000]
def s20_QM:List Nat:=[1,2,4,0x100,0x200,0x400,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s20_C16:=toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 11 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s20_PM s20_QM s20_C16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65539,4) else (12,4)) else (65544,3)) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s20s:=Packed.states g_in5 g_bank 12
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 1 [0x229a7]
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nx:=[]) (s20h 0 14 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl (by decide+kernel)
def s20_x_3:=toC256 s20_d_3
def s20_d_4:=s20s 13 [0x254521b1a8d2e96d1d82551b1053a5acec8aa1f04aa3659d642089692749676b]
theorem s20_l_4:LevelN true s20_T 4 s20_d_4:=levelStep_fast (nx:=s20_x_3) (s20h 3 14 [0xa7]) s20_cfg s20_l_3 rfl (by decide+kernel)
def s20_x_4:=toC256 s20_d_4
def s20_d_5:=s20s 10 [0x3ee0953f6c6e281a8cfeb0205e96f1d8fdd3b]
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nx:=s20_x_4) (s20h 37 14 [0x2e3af7eede0d4962ed2934d5d0d6a1042db]) s20_cfg s20_l_4 rfl (by decide+kernel)
def s20_x_5:=toC256 s20_d_5
def s20_d_6:=s20s 1 [0xff]
theorem s20_l_6:LevelN true s20_T 6 s20_d_6:=levelStep_fast (nx:=s20_x_5) (s20h 19 14 [0x598c87821c73]) s20_cfg s20_l_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L:LowN true s20_R s20_T 7:=lowSearch s20_B s20_l_6 (by decide+kernel)

def s21_T:Nat:=0xae2aa000ae2aa
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,10,14),(3,3,11),(4,5,21)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xcccccccccccccccc,5,[0,2,3,4],false):=mkSlice (w:=2) s21_B s15_B s15_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xff000000ff00,3,[2,0,1],false):=mkSlice (w:=8) s21_B s9_B s9_L (by decide+kernel)
theorem s21_s_2:SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,4,[4,3,1,2],true):=mkSlice (w:=1) s21_B s7_B s7_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xcccccccccccccccc,5,[0,2,3,4],false),(0xff000000ff00,3,[2,0,1],false),(0xaaaaaaaaaaaaaaaa,4,[4,3,1,2],true)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
 · exact s21_s_2
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(2,1,3)])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[1,3,5,7,9,13,14,15,17,19],[0,2,4,6,8,10,11,12,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,8,32,0x80,0x200,0x2000,0x4000,0x8000,0x20000,0x80000]
def s21_QM:List Nat:=[1,4,16,64,0x100,0x400,0x800,0x1000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s21_C16:=toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 4 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s21_PM s21_QM s21_C16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65539,3)) else (bif bt v 2 then (1,3) else (0,3))) else (bif bt v 1 then (65544,2) else (65537,2)))
def s21s:=Packed.states g_in5 g_bank 12
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 7 [0x315699026a493938291b2441561852f1efbb]
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nx:=[]) (s21h 0 7 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl (by decide+kernel)
def s21_x_4:=toC256 s21_d_4
def s21_d_5:=s21s 10 [0x12a1b01801027e70123b140801c3b3f]
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nx:=s21_x_4) (s21h 14 7 [0x17c39f6464f944]) s21_cfg s21_l_4 rfl (by decide+kernel)
def s21_x_5:=toC256 s21_d_5
def s21_d_6:=s21s 1 [0xff]
theorem s21_l_6:LevelN true s21_T 6 s21_d_6:=levelStep_fast (nx:=s21_x_5) (s21h 13 7 [0x2a5466d4]) s21_cfg s21_l_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L:LowN true s21_R s21_T 7:=lowSearch s21_B s21_l_6 (by decide+kernel)

def s22_T:Nat:=0x88ba88ba88ba88ba
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
def s22_Z:List SliceD:=[]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=fun _ h=>by cases h
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide+kernel)
def s22_PM:List Nat:=[2,8,16,32,0x80,0x800,0x8000]
def s22_QM:List Nat:=[1,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s22_C16:=toC16 s22_t.cuts
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s22_PM s22_QM s22_C16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in4 g_bank 12
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [0x7f]
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nx:=[]) (s22h 0 3 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl (by decide+kernel)
theorem s22_L:LowN true s22_R s22_T 4:=lowSearch s22_B s22_l_3 (by decide+kernel)

def s23_T:Nat:=0x8888bab88888bab8
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xf000f000f000f000,3,[4,1,0],true):=mkSlice (w:=12) s23_B s2_B s2_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0xffff0000ffff,4,[0,2,3,1],false):=mkSlice (w:=0) s23_B s18_B s18_L (by decide+kernel)
theorem s23_s_2:SliceProp true s23_R s23_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s23_B s17_B s17_L (by decide+kernel)
theorem s23_s_3:SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s23_B s22_B s22_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xf000f000f000f000,3,[4,1,0],true),(0xffff0000ffff,4,[0,2,3,1],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
 · exact s23_s_2
 · exact s23_s_3
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[3,4,5,7,9,11,12,13,15,19,23,27,31],[0,1,2,6,8,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[8,16,32,0x80,0x200,0x800,0x1000,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def s23_QM:List Nat:=[1,2,4,64,0x100,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s23_C16:=toC16 s23_t.cuts
set_option maxHeartbeats 0 in
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 4 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s23_PM s23_QM s23_C16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65537,2) else (1,2)) else (0,1))
def s23s:=Packed.states g_in5 g_bank 12
def s23h:=Packed.hints s23_code
def s23_d_4:=s23s 2 [0x4a1f06cb7]
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nx:=[]) (s23h 0 7 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl (by decide+kernel)
def s23_x_4:=toC256 s23_d_4
def s23_d_5:=s23s 1 [0xff]
theorem s23_l_5:LevelN true s23_T 5 s23_d_5:=levelStep_fast (nx:=s23_x_4) (s23h 8 7 [0x5d9]) s23_cfg s23_l_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L:LowN true s23_R s23_T 6:=lowSearch s23_B s23_l_5 (by decide+kernel)

def s24_T:Nat:=0x88b8f0f088b8f0f0
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,18,19),(1,17,19),(2,0,4),(3,20,28),(4,3,19)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s24_B s17_B s17_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s24_B s9_B s9_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true):=mkSlice (w:=4) s24_B s8_B s8_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xffff0000ffff0000,4,[0,1,2,3],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[4,5,6,7,12,13,14,15,19,20,21,23,27,31],[0,1,2,3,8,9,10,11,16,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[16,32,64,0x80,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def s24_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s24_C16:=toC16 s24_t.cuts
set_option maxHeartbeats 0 in
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 3 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s24_PM s24_QM s24_C16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65540,2)) else (0,1))
def s24s:=Packed.states g_in5 g_bank 12
def s24h:=Packed.hints s24_code
def s24_d_5:=s24s 1 [0xff]
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nx:=[]) (s24h 4 6 [0x9a]) s24_cfg (LevelN_nil true s24_T 4) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L:LowN true s24_R s24_T 6:=lowSearch s24_B s24_l_5 (by decide+kernel)

def s25_T:Nat:=0x8898889888988898
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s25_B s12_B s12_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[8,16,0x80,0x800,0x8000]
def s25_QM:List Nat:=[1,2,4,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s25_C16:=toC16 s25_t.cuts
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 0x7ff 0x800 0x100200400801 0x7fffffffffffff s25_PM s25_QM s25_C16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 12
def s25h:=Packed.hints s25_code
def s25_d_4:=s25s 1 [0x7f]
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nx:=[]) (s25h 0 4 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl (by decide+kernel)
theorem s25_L:LowN true s25_R s25_T 5:=lowSearch s25_B s25_l_4 (by decide+kernel)

def s26_T:Nat:=0x88f088f088f088f0
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s26_B s9_B s9_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s26_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s26_C16:=toC16 s26_t.cuts
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s26_PM s26_QM s26_C16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 12
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [0x7f]
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nx:=[]) (s26h 0 4 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl (by decide+kernel)
theorem s26_L:LowN true s26_R s26_T 4:=lowSearch s26_B s26_l_3 (by decide+kernel)

def s27_T:Nat:=0xac00ac00ac00ac
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
def s27_Z:List SliceD:=[]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=fun _ h=>by cases h
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide+kernel)
def s27_PM:List Nat:=[4,8,32,0x80]
def s27_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 0 0xfff 0x1000 0x1001001001 0xffffffffffff s27_PM s27_QM s27_C16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in4 g_bank 12
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [0x7f]
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nx:=[]) (s27h 0 3 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl (by decide+kernel)
theorem s27_L:LowN true s27_R s27_T 4:=lowSearch s27_B s27_l_3 (by decide+kernel)

def stop_T:Nat:=0xff00222a0e0a222a
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,3,11),(4,5,21),(5,17,49)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0x808080800000000,3,[3,4],true):=mkSlice (w:=35) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_1:SliceProp true stop_R stop_T (0xff00ff00,5,[0,4,1,2],false):=mkSlice (w:=8) stop_B s15_B s15_L (by decide+kernel)
theorem stop_s_2:SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[3,4,0,1],false):=mkSlice (w:=32) stop_B s13_B s13_L (by decide+kernel)
theorem stop_s_3:SliceProp true stop_R stop_T (0x2222000022220000,3,[2,5,3],true):=mkSlice (w:=17) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_4:SliceProp true stop_R stop_T (0xf000f00,3,[4,0,1],false):=mkSlice (w:=8) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_5:SliceProp true stop_R stop_T (0xffff0000ffff0000,6,[3,5,0,1,2],false):=mkSlice (w:=16) stop_B s23_B s23_L (by decide+kernel)
theorem stop_s_6:SliceProp true stop_R stop_T (0x303000003030000,3,[3,0,5],false):=mkSlice (w:=16) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_7:SliceProp true stop_R stop_T (0xc0c0c0c00000000,4,[3,4,0],false):=mkSlice (w:=34) stop_B s12_B s12_L (by decide+kernel)
theorem stop_s_8:SliceProp true stop_R stop_T (0x808080808080808,4,[5,3,4],true):=mkSlice (w:=3) stop_B s4_B s4_L (by decide+kernel)
theorem stop_s_9:SliceProp true stop_R stop_T (0x3333000033330000,4,[3,5,0,2],false):=mkSlice (w:=16) stop_B s17_B s17_L (by decide+kernel)
theorem stop_s_10:SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[1,4,3],true):=mkSlice (w:=33) stop_B s4_B s4_L (by decide+kernel)
theorem stop_s_11:SliceProp true stop_R stop_T (0x3000300030003000,3,[5,0,4],false):=mkSlice (w:=12) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_12:SliceProp true stop_R stop_T (0x8888888888888888,6,[2,5,3,4],true):=mkSlice (w:=3) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_13:SliceProp true stop_R stop_T (0xcccccccc00000000,5,[3,4,0,2],false):=mkSlice (w:=34) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_14:SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[3,0,1,5],false):=mkSlice (w:=16) stop_B s18_B s18_L (by decide+kernel)
theorem stop_s_15:SliceProp true stop_R stop_T (0x8888888800000000,4,[2,3,4],true):=mkSlice (w:=35) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_16:SliceProp true stop_R stop_T (0xc0c0c0c,3,[4,0,3],false):=mkSlice (w:=2) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_17:SliceProp true stop_R stop_T (0x3030303000000000,3,[3,0,4],false):=mkSlice (w:=36) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_18:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,5,[1,2,4,3],true):=mkSlice (w:=33) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_19:SliceProp true stop_R stop_T (0x3030303030303030,4,[3,5,0,4],false):=mkSlice (w:=4) stop_B s26_B s26_L (by decide+kernel)
theorem stop_s_20:SliceProp true stop_R stop_T (0x3333333333333333,6,[3,5,0,2,4],false):=mkSlice (w:=0) stop_B s24_B s24_L (by decide+kernel)
theorem stop_s_21:SliceProp true stop_R stop_T (0xcccc0000cccc0000,4,[3,5,0,2],false):=mkSlice (w:=18) stop_B s22_B s22_L (by decide+kernel)
theorem stop_s_22:SliceProp true stop_R stop_T (0xf000f000f000f000,4,[5,4,0,1],false):=mkSlice (w:=12) stop_B s17_B s17_L (by decide+kernel)
theorem stop_s_23:SliceProp true stop_R stop_T (0xaa00aa00,3,[2,1,4],true):=mkSlice (w:=9) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_24:SliceProp true stop_R stop_T (0xf0f0f0f000000000,4,[3,4,0,1],false):=mkSlice (w:=36) stop_B s17_B s17_L (by decide+kernel)
theorem stop_s_25:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,5,[4,3,0,5],false):=mkSlice (w:=2) stop_B s13_B s13_L (by decide+kernel)
theorem stop_s_26:SliceProp true stop_R stop_T (0xa000a000a000a000,3,[1,4,5],true):=mkSlice (w:=13) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_27:SliceProp true stop_R stop_T (0x8888000088880000,3,[2,5,3],true):=mkSlice (w:=19) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_28:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[4,5,0,2,1],false):=mkSlice (w:=8) stop_B s20_B s20_L (by decide+kernel)
theorem stop_s_29:SliceProp true stop_R stop_T (0xcccccccc,4,[4,0,3,2],false):=mkSlice (w:=2) stop_B s27_B s27_L (by decide+kernel)
theorem stop_s_30:SliceProp true stop_R stop_T (0xffffffff,7,[0,3,4,1,2],false):=mkSlice (w:=0) stop_B s21_B s21_L (by decide+kernel)
theorem stop_s_31:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[3,4,0,1,5],false):=mkSlice (w:=0) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_32:SliceProp true stop_R stop_T (0xa0a0a0a000000000,3,[1,4,3],true):=mkSlice (w:=37) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_33:SliceProp true stop_R stop_T (0x3300330033003300,4,[5,0,4,2],false):=mkSlice (w:=8) stop_B s19_B s19_L (by decide+kernel)
theorem stop_s_34:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,4,[1,4,3,5],true):=mkSlice (w:=5) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_35:SliceProp true stop_R stop_T (0xaaaaaaaa,4,[2,1,3,4],true):=mkSlice (w:=1) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_36:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[1,2,4,5,3],true):=mkSlice (w:=1) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_37:SliceProp true stop_R stop_T (0x303030300000000,3,[3,0,4],false):=mkSlice (w:=32) stop_B s9_B s9_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x808080800000000,3,[3,4],true),(0xff00ff00,5,[0,4,1,2],false),(0xf0f0f0f00000000,5,[3,4,0,1],false),(0x2222000022220000,3,[2,5,3],true),(0xf000f00,3,[4,0,1],false),(0xffff0000ffff0000,6,[3,5,0,1,2],false),(0x303000003030000,3,[3,0,5],false),(0xc0c0c0c00000000,4,[3,4,0],false),(0x808080808080808,4,[5,3,4],true),(0x3333000033330000,4,[3,5,0,2],false),(0xa0a0a0a00000000,4,[1,4,3],true),(0x3000300030003000,3,[5,0,4],false),(0x8888888888888888,6,[2,5,3,4],true),(0xcccccccc00000000,5,[3,4,0,2],false),(0xf0f00000f0f0000,4,[3,0,1,5],false),(0x8888888800000000,4,[2,3,4],true),(0xc0c0c0c,3,[4,0,3],false),(0x3030303000000000,3,[3,0,4],false),(0xaaaaaaaa00000000,5,[1,2,4,3],true),(0x3030303030303030,4,[3,5,0,4],false),(0x3333333333333333,6,[3,5,0,2,4],false),(0xcccc0000cccc0000,4,[3,5,0,2],false),(0xf000f000f000f000,4,[5,4,0,1],false),(0xaa00aa00,3,[2,1,4],true),(0xf0f0f0f000000000,4,[3,4,0,1],false),(0xc0c0c0c0c0c0c0c,5,[4,3,0,5],false),(0xa000a000a000a000,3,[1,4,5],true),(0x8888000088880000,3,[2,5,3],true),(0xff00ff00ff00ff00,7,[4,5,0,2,1],false),(0xcccccccc,4,[4,0,3,2],false),(0xffffffff,7,[0,3,4,1,2],false),(0xf0f0f0f0f0f0f0f,7,[3,4,0,1,5],false),(0xa0a0a0a000000000,3,[1,4,3],true),(0x3300330033003300,4,[5,0,4,2],false),(0xa0a0a0a0a0a0a0a0,4,[1,4,3,5],true),(0xaaaaaaaa,4,[2,1,3,4],true),(0xaaaaaaaaaaaaaaaa,8,[1,2,4,5,3],true),(0x303030300000000,3,[3,0,4],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(12,[(0,1,3)]),(25,[]),(26,[]),(27,[]),(28,[]),(12,[(0,2,3)]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(28,[(2,0,1)]),(34,[]),(31,[(0,0,1)]),(31,[(0,1,4)]),(35,[]),(1,[(2,1,3)]),(12,[(3,2,3)]),(28,[(0,0,2)]),(36,[(0,2,4)]),(5,[(1,1,4)]),(1,[(2,0,2)]),(36,[(0,2,3)]),(37,[]),(30,[(2,0,2)]),(5,[(3,1,2)]),(28,[(3,0,2)]),(28,[(2,2,4)]),(28,[(2,0,3)]),(30,[(0,0,2)]),(30,[(2,2,4)]),(36,[(2,2,3)]),(30,[(1,2,4)]),(36,[(3,2,4)]),(36,[(3,1,2)]),(30,[(3,2,3)]),(30,[(0,2,3)]),(36,[(3,1,4)]),(30,[(2,0,4)]),(30,[(0,1,3)]),(28,[(0,0,3)]),(31,[(0,0,3)]),(28,[(2,0,4)]),(30,[(2,1,4)]),(28,[(1,0,4)]),(36,[]),(36,[(0,2,3),(0,2,4)]),(36,[(1,1,2)]),(30,[(0,0,2),(3,5,3)]),(36,[(2,2,4)]),(12,[(0,2,3),(0,1,3)]),(36,[(0,2,4),(2,2,3)]),(36,[(0,3,4)]),(36,[(0,2,3),(3,1,2)]),(36,[(0,2,3),(1,5,1)]),(30,[(0,0,3)]),(36,[(0,2,4),(3,1,4)]),(30,[(0,0,2),(3,5,1)]),(36,[(1,1,4)]),(36,[(3,1,4),(3,5,2)]),(36,[(0,2,3),(3,1,4)]),(12,[(0,1,3),(1,4,0)]),(36,[(3,2,4),(1,5,1)]),(28,[(2,0,1),(2,5,3)]),(28,[(0,0,2),(1,5,4)]),(36,[(2,0,2)]),(36,[(1,2,4)]),(36,[(0,2,3),(2,0,2)]),(36,[(3,2,3)]),(36,[(0,2,4),(3,5,0)]),(28,[(3,0,2),(1,5,1)]),(28,[(2,0,1),(2,0,3)]),(36,[(0,2,4),(2,0,2)]),(30,[(0,1,3),(3,5,0)]),(30,[(2,0,4),(2,1,4)]),(36,[(2,2,3),(2,2,4)]),(30,[(3,2,3),(0,1,3)]),(36,[(0,2,4),(1,1,4)]),(36,[(0,2,3),(3,5,0)]),(36,[(0,3,4),(3,5,2)]),(36,[(1,1,4),(0,5,2)]),(36,[(2,3,4)]),(36,[(2,3,4),(3,5,2)]),(36,[(3,2,4),(3,5,3)]),(36,[(1,1,4),(0,5,0)]),(28,[(2,0,1),(2,2,4)]),(36,[(0,2,3),(3,5,1)]),(28,[(2,0,1),(0,5,3)]),(30,[(0,0,3),(0,1,3)]),(36,[(2,2,3),(2,0,2)]),(30,[(0,1,3),(1,5,0)]),(36,[(0,3,4),(1,5,1)]),(36,[(3,1,2),(3,5,0)]),(36,[(3,1,4),(0,2,3),(1,5,6)]),(36,[(2,2,4),(2,0,2)]),(28,[(1,0,4),(2,5,1)]),(28,[(2,0,1),(0,0,3)]),(36,[(0,3,4),(3,2,4)]),(28,[(2,2,4),(2,0,4)]),(36,[(3,1,2),(2,0,2)]),(36,[(2,0,2),(3,5,3)]),(36,[(1,2,4),(0,5,3)]),(36,[(2,0,2),(3,5,4)]),(36,[(1,1,2),(0,5,3)]),(36,[(0,3,4),(2,0,2)]),(36,[(2,2,4),(3,5,0)]),(36,[(3,1,4),(2,0,2)]),(28,[(1,2,4)]),(36,[(2,0,2),(1,5,4)]),(36,[(1,1,4),(2,0,2)]),(36,[(2,0,2),(1,5,1)]),(36,[(2,3,4),(2,0,2)]),(36,[(2,0,2),(0,2,3),(1,1,6)]),(36,[(2,0,2),(3,5,3),(1,1,6)]),(36,[(2,0,2),(1,5,3)]),(36,[(2,3,4),(3,2,4)]),(36,[(2,0,2),(3,5,3),(2,1,6)]),(28,[(1,2,4),(1,0,4)]),(28,[(2,2,4),(0,0,3)]),(36,[(2,0,2),(0,4,3),(1,1,6)]),(36,[(2,0,2),(0,2,3),(2,1,6)]),(36,[(2,0,2),(1,1,4),(3,5,6)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[1,3,5,9,13,17,19,25,26,27,33,35,37,41,45,56,57,58,59,60,61,62,63],[0,2,4,6,7,8,10,11,12,14,15,16,18,20,21,22,23,24,28,29,30,31,32,34,36,38,39,40,42,43,44,46,47,48,49,50,51,52,53,54,55])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,8,32,0x200,0x2000,0x20000,0x80000,0x2000000,0x4000000,0x8000000,0x200000000,0x800000000,0x2000000000,0x20000000000,0x200000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,4,16,64,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x400000000,0x1000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x80000000000,0x100000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 147 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (84,11) else (74,11)) else (bif bt v 10 then (72,11) else (71,11))) else (bif bt v 9 then (bif bt v 10 then (70,11) else (67,11)) else (bif bt v 10 then (63,11) else (59,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (21,11) else (10,11)) else (78,10)) else (bif bt v 9 then (76,10) else (66,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (64,10) else (60,10)) else (bif bt v 9 then (58,10) else (57,10))) else (bif bt v 8 then (bif bt v 9 then (56,10) else (55,10)) else (bif bt v 9 then (52,10) else (51,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (50,10) else (47,10)) else (bif bt v 9 then (16,10) else (13,10))) else (bif bt v 8 then (54,9) else (53,9))) else (bif bt v 7 then (bif bt v 8 then (49,9) else (48,9)) else (bif bt v 8 then (46,9) else (45,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (44,9) else (42,9)) else (bif bt v 8 then (37,9) else (36,9))) else (bif bt v 7 then (43,8) else (41,8))) else (bif bt v 6 then (bif bt v 7 then (40,8) else (39,8)) else (bif bt v 7 then (38,8) else (35,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (34,8) else (32,8)) else (bif bt v 7 then (31,8) else (30,8))) else (bif bt v 6 then (bif bt v 7 then (28,8) else (26,8)) else (bif bt v 7 then (19,8) else (15,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (6,8) else (5,8)) else (65540,7)) else (bif bt v 6 then (65538,7) else (33,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (27,7) else (25,7)) else (bif bt v 6 then (24,7) else (23,7))) else (bif bt v 5 then (bif bt v 6 then (22,7) else (20,7)) else (bif bt v 6 then (17,7) else (14,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (12,7) else (4,7)) else (65544,6)) else (bif bt v 5 then (65539,6) else (9,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (8,6) else (7,6)) else (65543,5)) else (bif bt v 4 then (65542,5) else (65541,5))) else (bif bt v 3 then (65537,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 12
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 4 [0x2302f5a1f804d14ed843182dad0fa0209814ecfc1]
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nx:=[]) (stoph 0 150 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl (by decide+kernel)
def stop_x_3:=toC256 stop_d_3
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 147 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nx:=stop_x_3) hs stop_cfg stop_l_3 rfl h
def stopd4_0:=stops 40 [0x4d3053d6059e2192a5c5168265528809ba949834619338c5209964a1376521ed54a1293820f8a48b653864c8b282d150e858183bc002ec38a9c0940488ae7c118005d943e42589a1f2850076581f1182cd29a03435f3e118f85819149300a841f2226160df42107c890462c03130424d287c866a7352a38f2345000812f41385,0x5a340f855625a1c7211093907fa8592095883f04861c228d046a94]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 2 150 [0x75d]) (by decide+kernel)
def stopd4_1:=stops 36 [0x7708087d05358b0d357b4558a3412ae47c228005d94230a70848be201327c31127b0a820921e32c61014fd88df06d148c22d18102fcfc061ad68c4668d5ac5245d68c1680d56a238c69c2068e218c0981f88269a850020f782f53904a764e318d3840d1c43181303f1050088cd05b5384318134508ca045c17a8d29733820fb1,0xa8417631b3e20c02a54887261342]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 14 150 [0x8dd02915d02ab9029144b2ad3]) (by decide+kernel)
def stop_d_4:=(stopd4_0++stopd4_1)
theorem stop_l_4:stopL4 stop_d_4:=(LA stopl4_0 stopl4_1)
def stop_x_4:=toC256 stop_d_4
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 147 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nx:=stop_x_4) hs stop_cfg stop_l_4 rfl h
def stopd5_0:=stops 40 [0x5aa3e2e97f0fc025f51d982dc4a6210f4c1b300dc85e44279a48613788920bb0d78847a46340d7a24118d035e0917a5ed374bc9762754bba7a9750fc33e911e89d42aa8f86bc3f12893e27546e19f34e0812e1553e238f94a083e1ad25006ccc24e1f1a3983fe931980169a86c1ae09d564e2486549343e4b006b343e54310bd,0x16f0af8a3e1a800b]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 1 150 [75]) (by decide+kernel)
def stopd5_1:=stops 40 [0xa008ce87cd721ea3842ca800698264f82e603e228f86a5452d50420b728837daa809d141be9559039e22099703e200a1f42a0e36c5040b9728e0722846c0863a1406468a84bc53a29194aabd010c1c9e050af9add835d831e0a3e96c5043611c29394444ad10f8f9c427a9830fc4a7811f4c083f0b79866a6b547a16fc028f9d,0x2e52338c80d18e3e198c10cd43461f14370d0b388218383129c8]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 0 150 [0]) (by decide+kernel)
def stopd5_2:=stops 40 [0x9ca04ee5e4230004c521f1c8a8c221f18ea5b044845360c7215195b0ed84c521f594c383f040970d99f329af43629e444e80df59f92758c98e0a03438066a88d4172825ec26382044a63e4d305b9534421e9aed820b1c90fb8a614772a5a443d2a4b0a8ec06daaa246650abf25718c39a1f05c3e25126a3842d88005c8264fb3,0x1b91040c70]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 4 150 [0x16639]) (by decide+kernel)
def stopd5_3:=stops 40 [0x59809f083e590880063e8088007d687611801f243e729951edf09dd1e4234e36520499359d3221dcc1062934e22908da2f004dd1184aa118a4a9c452a5a404043f0d12a967e469a00110a09c34d7e1fb4213c8c751f4c787e20f47c41a2a34ae0131a8ec4f2213d4c587e36309ca3d0eed05d53123b87743668ea600031cfb3]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 3 150 [0x8d5d3]) (by decide+kernel)
def stopd5_4:=stops 40 [0x321276fa1083e3908446943ba4e187ce2632129b2c21c641920186cc165537c9bf4d518dc270212e1749c30f9c4c64253600438c9804ca76986c124719068a8002a58078a4d8218e17919e946c11c5806933c09f144e43009d825aca21a9d733529790424d0c7c961b14f2598083bef8fd3]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 25 152 [0x10a0512ab22895357220512a62051289140a25912a6059]) (by decide+kernel)
def stopd5_5:=stops 40 [0x7300b3608e65185c10b55a38f852b9e06fb11d236482b8e860b365334d46801300c9c86696bb8435f1e680d0fbcf89c8e21b14f3807da93c6ce211e83cf923a98566a04339237c243b4cda80266541f158440046d4ed32e1efd2863655127654f500235b2be49e4186a0025762b08a11f14e4112a021f0d8c7d223c987d08fb3,0x18a8c27002d7287e0]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 9 157 [0x1814595814380a1c051602872b9]) (by decide+kernel)
def stopd5_6:=stops 40 [0x1c2c269a1490429c2706f40e5a02be5b85251eec0420f83a11a7dc59cc1a7990841f2d4d087e78aa68ce8182e39899f59d33a1dc2bec9c407854b7634f30b3ec0e58964f8270598b5c31f41cd8aa9c01b0d2ccc046d89c06e62e6c14ae3e16064525c02a107e0a86d523917704703ac072b86ee64730d0f0842a3412a0c913c5,0xe5b43ec0b0b80a48215c34396d]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 6 156 [0x34c653]) (by decide+kernel)
def stopd5_7:=stops 40 [0xb53e95009a34182dcaaa210f406e61723a98eee7070b0b836908e160215c377323985878429c345b62183a36b1828fc8a78a8a90216aa80df14a8e80f2a70ec9359a3a340c051f90c5b299534d8e63ab1a0509c1a69ca4130707e4906eb450e857dc1c41c0850785c2703511b6072c11f13980a4a0016e1cb167d8086d22938d,0x7e2ad44564770429f072281320]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 8 163 [0x2815d0974]) (by decide+kernel)
def stopd5_8:=stops 40 [0xb83bf034b22ba359a5a3400ef0449388600176c5281a24d64626b100da8b749d40023ca1f8c7031a3349a6a140089624e615436d4ceb04f697a6943f13daa46760d1c1f1589ed32368975a3090228e8c503749343e078067054c9c1920c545e163412daa4cec02c69ac1155d19c7e2ad4411dc21f1cee4dc2c222b47ab07e2b7,0x404b4344e08c1a6201327d150778005d9f05a022ba1]
set_option maxHeartbeats 0 in
theorem stopl5_8:stopL5 stopd5_8:=stopg5 (stoph 31 164 [0x3a1942dbb205740b2eba015d33ee8965d740a4baadd57]) (by decide+kernel)
def stopd5_9:=stops 40 [0xb9f1ca6ad2f3093884b4d9a5b4004a593956c83da5594ce129108f454a8f84a7025e6cd0fa1e310c720025270f8acc16e2a5108f432697916d3722ca7a6137905d88b4423d4d496e36f4d3a1e9866b2039aae402f48b21f4c1970c5aa10ce83e4404dcfc64d9683e6164c1f27041f2322cf7230e29d48005de8289c4648d92eb,0x4c9b50f18809]
set_option maxHeartbeats 0 in
theorem stopl5_9:stopL5 stopd5_9:=stopg5 (stoph 24 165 [0x57602b77b9756056602af015d80addec0acc055e56055e02ab015380aac054e02a3014fb3f6e5d]) (by decide+kernel)
def stopd5_10:=stops 40 [0x940ac34d4d9a26c4b6a6bd3303f316fa4086466d33e2680233b0e82368b0488f6c1a23cb34e064d08882046a64e4907f95750f42178026a7c4d1679a70c9b5a00a7a8f5e9cc16ef5a19347a09936a22f101373e729ad0f66cf6e259809e723e2a88bca083e0d413ca07c950019362b30acc45e214e792b8d038d22006e2f0f93,0x7cdb2b469b381263eca6a90fb1]
set_option maxHeartbeats 0 in
theorem stopl5_10:stopL5 stopd5_10:=stopg5 (stoph 28 175 [0x166ca2502e165eca294753428ed1640a254c40a254e3971]) (by decide+kernel)
def stopd5_11:=stops 40 [0x5620f8006e6508850f212b5859824f0307fb22c0087849824e860ff2cb9421a920010dccfc17818d198c002090924e03e88685c68f43ead107cd0b8d4b43ea49a1f03cc335901016722e327a618bc86362180fb002d33e0ea068c4f18c0816f60f88e005c2cb4227a2e10c3a1b4c392c84ce521874ad0011c34c265ca0830eed,0x1109c4f20ff276482]
set_option maxHeartbeats 0 in
theorem stopl5_11:stopL5 stopd5_11:=stopg5 (stoph 24 183 [0x251d2281640a2575d9743928ee818cb8ea79]) (by decide+kernel)
def stopd5_12:=stops 40 [0xc4700786e27c5d3823d865c9e9b6d5c804dfb2d36d884f33864a8e60eba093a020297168d05d537a1ec234e088fe8ce9bb56a61372a5c026dd0f69335881875392af83fe91f0d5612107c5a2210887b80db2c1b5da2b1802447d3e1583fd23c1121011386a6d47d36a8cf044b91f13400884e1f0e4c126660ff1761c72420fb9,0x421baa3736ea1ff5f981538260ff40f548029715382287]
set_option maxHeartbeats 0 in
theorem stopl5_12:stopL5 stopd5_12:=stopg5 (stoph 19 187 [0x2205b6059af5af502cbaea150aa5754a059]) (by decide+kernel)
def stopd5_13:=stops 40 [0x41b8c9204e398a71c432d4e296e013868f4ac62dcc0a0559871c4fe8ecac68f438e27d53924088671d4197387c690498c9c11f1386dc423d005b8c9c12339854f084316d029d007810f01380e27d095b001b936f8847930a9c6ee214b4c1a7fd09968ddc420f4c4a847e07095b0eca84d1a2023ea3a0011584f8360f58420fb5,0x5837546e2a9095a0ec6f6d26606f2e2308cb4582ec38ad292]
set_option maxHeartbeats 0 in
theorem stopl5_13:stopL5 stopd5_13:=stopg5 (stoph 10 184 [0x17f33e05f6174974]) (by decide+kernel)
def stopd5_14:=stops 40 [0x1347a444616d4f140d149e3304c7041e56d3193aa0040bd3e65113a037d33c6547000a0040d380e1230cb843e1d371a4f08c00cb4acac053865db4a72d1780150a8fd46e15b4dc62f80150a3e6e11f432e110f414e601a82767cad3923e846506528117609ac246bcea4033c102f4f8d219149700a841f42a60e1c166842138d,0xd350a00416d3ee1609cd47]
set_option maxHeartbeats 0 in
theorem stopl5_14:stopL5 stopd5_14:=stopg5 (stoph 32 191 [0x249570128ae55c040b32e058f00bae40a251299f902ab9]) (by decide+kernel)
def stopd5_15:=stops 40 [0xc6982b3a90346237e1c656308d0205fb51a065651a3319a6460816ac34663000a01f80cd2a30d6826c66ad4f245d34c0a0da2ab609cf46b242825259a6a340083de7e866ab26b347468183a18a0c44608f896d1b4c667134d42801303f6122ea7904ba4507718c4d36904b243de5e280d02f4f946c1a3048504ad3182dac0ff1,8]
set_option maxHeartbeats 0 in
theorem stopl5_15:stopL5 stopd5_15:=stopg5 (stoph 108 198 [0x4a4515bb25f2881592e826e5d29daaedea825760bc502bb248efbfa57a54558e9eff7bae815d03125d56e8144a9a154a051d992ba1e7c4aac0a45d724825579f9cf89492860c94300c0a18953572282532ceb]) (by decide+kernel)
def stopd5_16:=stops 40 [0xec87b372b1d2449807a2389f06c49e0b563704627b0a991c23003274eba85aa9d5471823816611c1c16a63c0df087c4ef2e24f16f1963080a7ec4ef876834f18f043f03a0127b274e9a33c63c0bf3f03a02a0b13c61fab47dc0919c35a79a1f09d602d588c556a68487471b0080b53ea3049d146b059b1f27182319a058c0fa3,0x1580e69f13407a2459f174]
set_option maxHeartbeats 0 in
theorem stopl5_16:stopL5 stopd5_16:=stopg5 (stoph 53 213 [0x2c61bae815d22ba654292eea958a059628165d62faafbd5814c55f7faabaeb17dfef4286ad0ac75d428164c3512b]) (by decide+kernel)
def stopd5_17:=stops 40 [0x7d06e00172201329c6260b322f93905c8804c9f38982b5a198009eaa3e133056940296118d402a62a6bf43d000839e7e1a6e947a097249a9aaaa0a2f21b90049143d901a305d9f0ad60862d0048f187c0c32790cac1f61a35168808e1a6e70430f89de3e31a28f11892351f4ed87e2319c86e36fb01a13e1b3023146e36fb09f,0x1571f16dc821f8a897c9bb68cd0f8ba784277c2774770d689]
set_option maxHeartbeats 0 in
theorem stopl5_17:stopL5 stopd5_17:=stopg5 (stoph 9 150 [0x6c6036316dd39dd9]) (by decide+kernel)
def stopd5_18:=stops 40 [0xf25e9bb43fe489e747b186fad0f82e32b63a57369a11808b2cc75deaa8b32a8cad8e95c4e682e4c7492a110f7902fd87632c047c3d3ca0fcb7254d8c0951f08e0bb18db48e4142309f8c41766eb52b362aad006c3107c72601be86e0017613b3e2b2b7879d3a982dcada8f40278d9686e4421e9834e0a98420f85bb810274fa7,0xc3350ab84573c89ec658a5f71bbd1b]
set_option maxHeartbeats 0 in
theorem stopl5_18:stopL5 stopd5_18:=stopg5 (stoph 13 217 [0x22ba6574ca9c72059b6059]) (by decide+kernel)
def stopd5_19:=stops 40 [0x5c422e406e683ac08e1a1c94d910233087e0d30a9d60862d0069f702687c8e4972f2a8272cca08bdc94e095343e2380b411b3e2708437f16e001760a73e2b08800bb19684051e43929021f1c9bc410a9ea7b47e9eb0ee0df5180fbb274f4a2f30098016aa1f13894d0d629e9abd3a9856a32b5721575718c099087e2a22be4bd,0x38aa2d84085546820e4b8c92]
set_option maxHeartbeats 0 in
theorem stopl5_19:stopL5 stopd5_19:=stopg5 (stoph 9 220 [0x5902caf7ed3]) (by decide+kernel)
def stopd5_20:=stops 40 [0xb01caaac1622e34f20c3156a0bc00724b084e0c864622832f6064419320f8cc01bcd0dc65ec0c8ab510d684b4978cbd819106483ecf86a1c935909696107d1a11011649941b821565443a500c9c4365e0d384b552338646331737996e0c9061a0bf734087c87049ef480123d43011b493c8041c53f1482ec8faa57200065cfb9,0x13893610f93a7cc3b8b9422b59c9f14ce2e543ddc2614411380e]
set_option maxHeartbeats 0 in
theorem stopl5_20:stopL5 stopd5_20:=stopg5 (stoph 3 224 [0x519]) (by decide+kernel)
def stopd5_21:=stops 40 [0x18c6c38ae118554800cbb2d11692f248b2d15082ed43c232a001170e29f0501b2128186a2bb895d8b6131c830da002570dd9f8a6131c830da002570e49f8a42c7098b40127d8e4703098b4028058e53fea170b07ef0841f1695d56213fa2114370fca962b7046355812d65a49f10bca7ecee9f91ec220cac93a9ea7dcee9f57b,0x120542a1b167b5]
set_option maxHeartbeats 0 in
theorem stopl5_21:stopL5 stopd5_21:=stopg5 (stoph 13 222 [0xe1ce2b9f18ae99f6f55fe5d9]) (by decide+kernel)
def stopd5_22:=stops 30 [0x7e4272a0b95813908ad771bd50dc50e19760186139087c5a2e54ea16508a9f708450de934e1af08da1795a7931a8abd83fb84c0de540aa4e37b52e606f308f84e38305aa5a800aba998a14132a0e061280df60fe4c602360993e09c0065dca445a65649172915082ed6161195a40008b87153a9]
set_option maxHeartbeats 0 in
theorem stopl5_22:stopL5 stopd5_22:=stopg5 (stoph 9 225 [0x1d755d5d2bce7d7f]) (by decide+kernel)
def stop_d_5:=((((stopd5_0++stopd5_1)++(stopd5_2++(stopd5_3++stopd5_4)))++((stopd5_5++(stopd5_6++stopd5_7))++(stopd5_8++(stopd5_9++stopd5_10))))++(((stopd5_11++(stopd5_12++stopd5_13))++(stopd5_14++(stopd5_15++stopd5_16)))++((stopd5_17++(stopd5_18++stopd5_19))++(stopd5_20++(stopd5_21++stopd5_22)))))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA (LA (LA stopl5_0 stopl5_1) (LA stopl5_2 (LA stopl5_3 stopl5_4))) (LA (LA stopl5_5 (LA stopl5_6 stopl5_7)) (LA stopl5_8 (LA stopl5_9 stopl5_10)))) (LA (LA (LA stopl5_11 (LA stopl5_12 stopl5_13)) (LA stopl5_14 (LA stopl5_15 stopl5_16))) (LA (LA stopl5_17 (LA stopl5_18 stopl5_19)) (LA stopl5_20 (LA stopl5_21 stopl5_22)))))
def stop_x_5:=toC256 stop_d_5
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 147 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nx:=stop_x_5) hs stop_cfg stop_l_5 rfl h
def stopd6_0:=stops 40 [0x41f1e801fba3f0410147d01e987c1ae0996c005ed9d8e1d1ecc2d980772b8431e4c1273307fa5d802420fce41fe9ec4379c0a24d19ac102354b660ecc078782139ca82c7f250824be00df29fa824281c3f9836e01bd109884fa68dee8de615b85c4433d2a18047e17110be950c7f043fd4be110027a0932369836e0070a20fbd,0xf108]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 41 150 [0x15fae8aa01a2aeb91a2a8e8ecff6f3f93fe7c0b9f0339e7e567ccf8c667c48f1]) (by decide+kernel)
def stopd6_1:=stops 40 [0x917db017d57d422141e3fb457e71ee195083a7d2008c4de195b0afa8347f3c4014de17b4f77986892b58c5ea1957838f8e349860266cdcdfa2fc00867a60266bb9bf47f10bee0468b7ce5dc20e9f413da9082661054fa08df697c027e08946b79acc3f9a099a63e6d1ffa447d8456fe0502d6660af296e004ffe0fbb]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 39 151 [0x1630653a29c10fdf3e67fdf9f3fefac33fee67fdfdf588142431d]) (by decide+kernel)
def stopd6_2:=stops 40 [0x7034c83c48c7908e0072d065b408122ed20d767908e0073904b9cd201ce413cac7e6900cf41098dd1f3695ed1f403a287e6a70147500e6a0863b2d86755cd007390449da411acf201cc413c7037aa741251c7ce2389109ea84c7f37f824be389488fb498615b8010cf4c2ee217d68afce1ee17d4410f9f]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 50 153 [0x57115fc4dd5c56dc0b28eae6ad2a0829c4e2b9dcd4044dc639cf2f18220dc4e3820bdc]) (by decide+kernel)
def stopd6_3:=stops 40 [0x2bea45f542a3f89dd3e8067a8980820acda03d31f0d8a7d4809167906b826b638b47ba4e186b30021ce4c37310de67373083b1229704158f349c3049ccc1fe97600439c9824dcc1fe9ec4379c0c68dae7373083b3c827d29144820acf20811acb6019d8205bb6b169a3d9a24ed20b74ce8ff9]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 37 154 [0x11c58a29f3beacbdac97ab7a95a817debc91f7e7aff7f7aff7f7229ca8144644571]) (by decide+kernel)
def stopd6_4:=stops 40 [0xf94025b9410dd494e5df031a333a25823803b393929410c3e33d808cdc3425cc076c87c37047076010eb9fb26187dd790fa20bd198b443f30cde41bb00de899442faa171ff02344de89411800132f0439de1854c9f4e0a11000b0687e60dbba84c2c08840230033d2bfba6f21014fa0cb7490ff9]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 32 160 [0x132dd7440c5d4ecbc64b83a6eeba229ce797af117d57d5]) (by decide+kernel)
def stopd6_5:=stops 40 [0x20257d442870b27e082aad3ce160ab408d5033e1554287c9f82055b4f11aa067c4a280026743f040ab6ce19f2dc12e155477041050559f3686bd0fc102add3446acf42aa29ae86253e820828e3e36981c6b3750e8bf0038d107cf54363f82384a5f009f822c2adea191fc7ca211e80252a3f0aba7340d146f20ecc07628213b5,0x67c102acf8bc22004fcb]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 50 160 [0x10b19ac0a7b52897d84c60150bda6811291497698deaea39bae88815d97af8c1749]) (by decide+kernel)
def stopd6_6:=stops 40 [0x4457600433de05f8825227d0070f41f822018a3f268053e4ab14d743629f4e1aa7c033b0458766b00cf41040c71f368594156b7a88cfe46307f498619bc46485760ab10af4012a51c0041af2fc156217d0d787f08c008997f047e1180157827b5227d042350559f2f13a81620cf82409d4156bf]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 54 163 [0x7ff8618057e02b700169802cf0059600b1c058615d440aec056602d32bbaaea016980b3c059602c7016195d55dd4e015f80aec056e02b3014f80abc055602a701518d6053e029b48052e9]) (by decide+kernel)
def stopd6_7:=stops 40 [0x222cd3f827ea9770b3a3f00094f85ad227d009fa2404b7a8b53f5158e3d7751487f0ac8e63da4c30cde23242bb0518867a253008fc146217d5138ffc01469f9c447f485f41028c51f2e844009f9a4042894de111eec021a4043ec2f2a006ec6660a3147c790bc8e676a2527e6000824fb7]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 42 181 [0xee5cbb972dd25d862532fb8c894cbee48c914e76c38a0e4244d726b1]) (by decide+kernel)
def stopd6_8:=stops 40 [0x510897927d005f9624b2dea410a3f1fce26bba8f4fb12992b53e982dc2de211e801f3a7ea3b1fc4a7790d6a016fc08fc7ce896f51c8fe16f06dafaa370a351fc7ce096f51985188fe16f488129a7d00cbccf4b282de09aea8bd3e85bfa0a3e3d11293f30cde22bb00219e852d77058af60db2fa002d658f9f]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 43 188 [0x3badd010b2bb42e140a0ee44a4591282cca99155c60a698e8eba46ecb9]) (by decide+kernel)
def stopd6_9:=stops 40 [0xb43aa84bc5308ca2ea09c742bee0c7352028e73904cb0d6ea7a83a39a857c737504ca3e8269dd8e6b3063b29c559d44b231cca08516eaa3e96ea361671041137551738e5750429aef44f66504fb091a07ed3f5238fe903f6bea9143f8061a67a59809aef40fdb3de4293e9a4fcb1089412bea437f]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 49 195 [0x819980cbc06661032f01959d03273a0656740c9cc503230191bffbbffc0c7c0636031f00636065ba9d9700c5c051d1d42847740c5d2ebbec74]) (by decide+kernel)
def stopd6_10:=stops 40 [0x52d9d723814375508e0069d0571c059b557f2d46466754001cd42d2cea69cd4b348013aa962d9d5f9500d1468140755071b7505cb388470039ade70d3889d94b3aabf8aff28218eab6199184076750431d37d32e9e0428fd3466a4fa0816813c1c293d5]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 64 205 [0xecb972c9bc968b65744a4508a4b24972d30443952dca29cb0289649044be2a4532cffffffce94ae53775337e7cf9eb51ffe1fff1]) (by decide+kernel)
def stopd6_11:=stops 40 [0x163c9f84359e86fd82b153e019b8210bb6738ca7700cf410bb471f36804fc116356f52487f00cf41261c7cda013f042eb5bc8ce0fe38435a8004ca9ba46ea0c178ae23932b71c21ad4002652df42467500c5c1034d95c03370412f6ce2e917730e6b20739c826581f100c7a61bae06ba2151cdd4e2e9f670e6ea39114fd]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 47 190 [0x431d70e06fe10300dfc192f2e1d382081bb8af03735781bd803770206e6033301b78740d5c06a61d034f01b780c0c0686975d]) (by decide+kernel)
def stopd6_12:=stops 40 [0x1821ba868cbbe063466708e0044e4fc14dc23801a9c724765177b0b260939c62467508c00cdcb301586aee8342c134b730c4aba82b0e8e1896ea4096370bf82187e47019186e0820a30fcca1d167a53e019d8260ad659133788d6638435a8004ca9c15b8205233a8665814d56e0018238fbd]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 29 205 [0xd55d559d3513ffe44b445de7740e1c22070e03833a070674765d0e5cb1]) (by decide+kernel)
def stopd6_13:=stops 40 [0x2821cd416639404cb03e2012dca086ea5994efc15b9448cea118019b82068ab3c633788d6638435a8004cb1b82c5b9836c73752cba3b802ce2fc0733710c9770b3c066e71b2770009a5c7245eb005de8ee019ba2602071b338066608172ce616518d9cb2a4ef11c90d6630439a89ad81a31ca026581f10030fb7]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 48 226 [0xa4bb49652a56b32c65cb0440a57896bc45e7c62e9173cad4919295900bfaa2509d5512fda8bed53]) (by decide+kernel)
def stopd6_14:=stops 40 [0x143177a7704a4b47e593c89dc4ce913e952cbf0472147b06ddc6ea4b142cea1c7d3ba4b8dd4b369dc0327113b0816c38eb01bed9c033744c2cc052aaa026ce227406fa12bd776c1575e63b92f58c09947741098001696231a610346378c59ab8e5d3bc604d5c72a9dd02463ac47240028393b3]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 67 213 [0x3c30078603bf0703bf01d9896075e96225c672a83aac0eed2f957d9cab2076e5eff62b03b34be35f671ac81d7adee833ef0139c0eac6b03ab2b03a701d38744319]) (by decide+kernel)
def stopd6_15:=stops 40 [0x60b70f88847a2f35f496639775268fe25d5f44c2397739287f0a5ab7000b163b08606d8e57a00b2e87fc0142c006705438f8dc02704fc1422194efc13f545a34ee0c9415693f0e98e56e00b428fc34a5bc3a639b3968537aa1cd9c4323bc1082d5cc230033d2cfb05e239ba86cd3ee46050c7375391a44fa005debf]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 36 241 [0x3ba92e98abbacd17ca578ba2e92db56588f3b6229e586266a254f3f3c]) (by decide+kernel)
def stopd6_16:=stops 40 [0x1c68a555de82750431b3d82ee0812e0813e673938fb21417a825c39ebba94c7f485f41025c7327d9d4a21dc033d041ab56d043906d623710da3d85c411290220d3d90ff52f8cdcbe8220b3cb4ec92f8404be8460067a08836d044a324c8fa5a51ccdd49e4fdf4e11b500142a8615b8e10af610265038120054d404243e2bf]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 35 243 [0x94c0b2ecdc57b605e76c75c0b220fba889621d08e6a73dd53f35]) (by decide+kernel)
def stopd6_17:=stops 40 [0x51a0ab43f0423555e40dd28070908d59204ea4fc11065e0e120cfb243f0441a78385191be155206a3b8220b3c4a2c917c233d044020a7c6d04ba2087cbd4ae1fc230032fc8c0a19e704097487cda110027e727435e9f62f520d8a7d0571b382cd77a8b3c64ee8013338066e08a2b38066e8980812f00fe7]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 43 247 [0xf66bd77ab7eb26b35d9adfaebd622c5a28bb94e205912825962ba7ec4a988ca607d69]) (by decide+kernel)
def stopd6_18:=stops 40 [0xa591fc63a85ad57cb56840f1eec811210f8fb42a357c96a85a927e1db6410f8f8a8c3fb2044820cf89e118015d9044dac51e826f4044a08dcbd822581db063b00896076c262c8f8b611800833d136a07f51dfa0896076d932e820db6831d81312090f9e451a820f4fc41a81b5649dc8c681af20bf]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 35 258 [0x94507fac8a65428f3b6051957128c87ae4530280519e76c479db57]) (by decide+kernel)
def stopd6_19:=stops 40 [0x299514c6bba984fb641394fa72b133a7752fa152d3f144ade7213ed909dd3e804fe010774e529dc96eb7a974fb641b34fa111eec021a4f611801933b2d8a16bc18e8f611801933b133a07742629ec2025f423003267a39b41b1a3df59020db687753eb2063b1d04c59243ef2a5b7f]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 55 264 [0x83fd7ee32c5f712ebf735a2a8b953028c87cd5ab0d310ff5c887ad8aa50f5c889448bee0721c0a250e0714c]) (by decide+kernel)
def stopd6_20:=stops 40 [0xa6d0ff498619bc4648576c8433d13c8bf00118fd2430bbc45ec42fa14f49cbbf04045a7e0a1454bbd464b79cbc29ac7f11ca04553f057ade09d4078b24fd4d23f82e57ba0be839d01265fb2c4be9cb4299c7f2d88e6d1f830d6f24baf64b9649f46c65af47ec8822ef]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 50 274 [0x406e5f7e7ef20572fb80cab041feb3ddca083fd7ced88f3b695851c48a1a712f9a052f9aac53]) (by decide+kernel)
def stopd6_21:=stops 40 [0x867c1120e154f146825113011055edbf10799f044838553c51ac107cc52f00cdd1301106ceef7044838555c51acde6083559c23003370441b389bcbb8a35820f66f3036aace118019e8220cda089070aae8a35820f67b31b6883581b504db75537a3f398b27876d23a692d585a952f0ed82087d1e40e62ef]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 16 278 [0x854dc64dc9371371107d1]) (by decide+kernel)
def stopd6_22:=stops 40 [0x26f453a83f0441a787f463a87e5ad59e08b56cce119b82207ab38467a088041cf8da08b63e0a15ae58231f045a7e0a14ee91ae8453e08b34fa80895bd4e63f84553f057ade0b95ee827d38118f824d1fae08c3e0892cf044e25f54e23f802fcb67010ee90f34110044844e0f9c0e141a0daa7718eabe40f5dc20ebe8a8c1c2df,0x4f2]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 22 278 [0x512ab895337045505707631d15d337]) (by decide+kernel)
def stopd6_23:=stops 40 [0x8c00c073a810ea0498a4c81f178440080e7404988dd01101264bb43f046b02160993c031f040d364f0778063e5b54de0ef0440fa7a9f43f8067a89809b6946ea488623e79009fa240423b5bce723f8239badea7b1fc33628f41cd44da8fce667d89e45229f43fa211e89e4d203fad13f53c853b8fe40e66fb]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 11 282 [0x31c55c118a0164]) (by decide+kernel)
def stopd6_24:=stops 40 [0x27e8885ee408e7e9bc3fe8fc230002a5804eb01e20957902dca6f22990422db85f800500fa3c8079d1008a68ee019da260205cab58067a898088503e6d009fa2404b7924c39e8fce7a3bc15869e1a14f617f6035c134f1cea6f0f482207d3d506150214fe3f9cece23d839c1308940930440faf]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 11 246 [0x15d7f0473482399304734808de9]) (by decide+kernel)
def stopd6_25:=stops 40 [0xd1839f69e14f64e6cfc1808b65e0a150254d9c96282fb425e905bd5221fc05465e227406f904de013f448083eeb79d247f047475bd51e3f926c82dea8d1fc2ae7d90e4be95c43f8be59181103e9ea8b1fce8a416f5448fe7432047415bd50e150a0fe0012ae1e23904c22504541300015e40faf]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 19 251 [0x4dc55cdd5d3370411dd2008ee91157]) (by decide+kernel)
def stopd6_26:=stops 40 [0x118019c1808b54c6fc1808b67a0a162a04db7525f9046f0cda8235e2ff46fa4e1872788e486ab2021cb4466c114a578008e1f49861b3c45d640436d114a6f25c906da19b4de339607cdb38a55759009cb6d11996f13bb6d1d0b05facbc416dac366c0809b6847000220913ad]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 20 256 [0x82458121d5e208fe04836b82438120c08fe047f023db3c6bc91]) (by decide+kernel)
def stopd6_27:=stops 40 [0x33616163d12aab720161087c7ab085fe19b43f0b29065e74d43a5844fda12a9ee19b20b097d08e906da41321d18be846c83938fe6931b846c832f1fc8bf004a948c10a47c6e015268fdede917e229108f40066d021127e11d20abc0104d0fcc33788aec80867a2334114a3f9c414dc336c17f8465e19b448de019c014240fb7]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 48 291 [0x65772542502ab9cea05445572b9bd2aaf256b52979555e4572b1b2885442d788655c50aae020cbb]) (by decide+kernel)
def stopd6_28:=stops 40 [0x2daa6f07782ac7d3d5461ff1565da08eaab7aa842a7c7fa8b78455013a9f82e4fb076d04fa4c13a9a7754e97e0ed057a6f009fc0220a9d453baa6d7b0d9afa0d740f4abe0934fc21a81015f41a680ef076abea990a971fc1db891f42300098d97aa54b7851d9681098cf99c01305074f47fb8831d095433610fb7]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 13 292 [0x11f6e825180128c703444a459]) (by decide+kernel)
def stopd6_29:=stops 40 [0x554a6f261b02035976bf3823aea05f684bdacb7aa9c7f06fd641d6d378456b2af0475946f08c000a95015604e9f17844005bd47e1e72ee0b96d742b36d3ab96f06b8269e39d4de1e90558fa7aa943f8cedb6824c1301180010ec5e118019e82060d63e6d08800b7687e118019e82086b368057a3015da081a758fcf]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 9 153 [0x27bc7deec9471]) (by decide+kernel)
def stopd6_30:=stops 40 [0x7c13f0519f3c96fc7d8609fb3c82079b5b20bbe47b0410d530066ba21d4fa1276bb3833750e18a47d16c96e8218e9be9974f020c7e4d34cf410215974186c12b8666d0f58265d0ef8667504d75003cd8ea08336ca8042b1e41067590e0a9f028c51f3cbc1d2846dda1b297708d78e95155a8aab2de2fd65e20b5d60836758fed,0x2dfa7b]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 18 297 [0x110127f0e68340bef3de2594c4]) (by decide+kernel)
def stopd6_31:=stops 40 [0x47a9ec10c15ad93153d966020adb5b208af61df7cb99d847b105e43bef9b99d847d8610cf379868106dac6069ec230007059d9d7df23431f1f6181b6de4b868ec40269b597053d84600576c8112d6c3baf91c643eb4f6e9f32487cf23eb1f619233c8067659808146d6c5124f84ce85bf7b]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 53 300 [0xd7205229b6d1299633dd38cf71582f74f5f5893f818157f12a628355bee20522894ca98a61c443f74c31]) (by decide+kernel)
def stopd6_32:=stops 40 [0x248cf2f9b00cecb301146b60d15ec1e28edb006360a94f6d8132d8067689808636bb09913d803ccefd27b047acf3e287dcc49a0f749c30f9ccc64297600439c987cdcc6425ef0066b621d4f73832f37c1c3411a49ed23ac846813400a346c106187e964192f7e996cf027c7e9624d0cfb]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 69 313 [0x25cb2e0150a232f0591b625f7002db974c0a2259d725aa205129150b3259129953228c8261bed4c39fc79e7fd626eb48fd64fe21e31d60591]) (by decide+kernel)
def stopd6_33:=stops 40 [0x5c54f600146cec96ebdbaa0de4ecac3b1b732a7b08d61975a8109f42ca5ee130212cee930c3e66632117600433984bd987cb98c84302345ee727308c00899d852df211a43dbe6c0166b7c13b7f354bd859d3b0e9a7b066b5b08cedf36fdb00099dda7cfb]
set_option maxHeartbeats 0 in
theorem stopl6_33:stopL6 stopd6_33:=stopg6 (stoph 99 329 [0x188f140a252288f945290acbcb8c52359f716291accb9ae1ee98a46b32fae211cf77291ac67b8afdfdcf702afe2594d34c5fc4a65193d51292e298ca0f46fb8aff6d0d45fd356d382d964a654c8abf9dcd92b513759]) (by decide+kernel)
def stopd6_34:=stops 40 [0x8fc335b19fa7bf4cb6781063f4b11ea84154432098a9ec030d02159dbf5830d7b12ba0186c12bb6b072866f23674f611415bf8cec822bd8cf503beb9884f233d6077d798610cf379868106cd611800382c76181b6de4ece85c347620134ad6118019d82256da848be5910c7cbd865090ff9]
set_option maxHeartbeats 0 in
theorem stopl6_34:stopL6 stopd6_34:=stopg6 (stoph 38 351 [0x1421a0144bef1fef24c78ac0aac4a1ab9fc5a73fa02d115f5615127f95955b5028c87]) (by decide+kernel)
def stopd6_35:=stops 40 [0x23000c2d808a264b3b306dc028107cf4eda3f8440030b41f8394234e693861acd40873923795d8008e3749861b9e00cd6c43a876b4f61270cd6c6869ec29ec9c1979a80e1a08da4f691d6423800138d82cdadd460a5c336b184a131c5ec028287e3676917b041861fa590653d8d0583070ca0fbb]
set_option maxHeartbeats 0 in
theorem stopl6_35:stopL6 stopd6_35:=stopg6 (stoph 24 301 [0x8c7dcd710413dcf71e75ff582cb8119]) (by decide+kernel)
def stopd6_36:=stops 40 [0x704045a760a1454b98e9d02ce808c00099daabd7b7eba8bd8a5d6b8c9ed000608e5022a9dbf582bd7b159ad609d4078976a01c687690f6019d8218daec2f63414183a001e677e93d825d67a0283ee65511ececa87634e64cb00ceca9e8fd646b4f64cb34a0fbb]
set_option maxHeartbeats 0 in
theorem stopl6_36:stopL6 stopd6_36:=stopg6 (stoph 48 358 [0x47127f42b0356193fa9631111e224fe18c8618144a3222ae43573f8b0289498f98f]) (by decide+kernel)
def stopd6_37:=stops 40 [0x12dce7820cd6d9171d1ec033d2cc0419ae820d7d079d04ea1654f6b1817308ced620474bdc2604259dd263eccc2bb50219cb6237abb7cd8008cee12f7490c273bc119de04f603e33b101a049d3d863403068233b68bd853d272e676d2f6118014223e7646d7b]
set_option maxHeartbeats 0 in
theorem stopl6_37:stopL6 stopd6_37:=stopg6 (stoph 65 363 [0x1e70c4566b028948a0827f0c315ccfe1f1667f18c909fd39fc115d1443573f8b9fd5d94104573f86ae7f02889538f1]) (by decide+kernel)
def stopd6_38:=stops 40 [0x1c647714de15b2f6089063aad8460057a18b35d042a07ad3e880592b68225ae831d813148cf208b8ab3c31c452f9dbc1468ee08512d3c4ee5f41066b615b20bcb247b04d746661827e7c79a4c306dc003cc41f3d5588fe10882e2fc05c66e0b348c9dd000637059866ae3094263aee2081e6913e8774532876f77]
set_option maxHeartbeats 0 in
theorem stopl6_38:stopL6 stopd6_38:=stopg6 (stoph 34 273 [0x3cf6e1eb528825f812ec1cb70e36e1c412cc6bb950b568ec960b960960b9691]) (by decide+kernel)
def stopd6_39:=stops 40 [0xa7a4e4ee09236da80835bd5723f85a537a061dccd020cf8bc027e08ef181c0477c019a7887503868de083243f269a042b2f061ade33d40ef9ee083108fa0860618f93c1861c146f08c00199e821503d60db4fa2010e1a37aadd93c402917341062e09f13c4026810a7cbd56a3f8804186b7aacc7f0ddaf633d40ef9eec8b92fb,0xd0465ed16f0]
set_option maxHeartbeats 0 in
theorem stopl6_39:stopL6 stopd6_39:=stopg6 (stoph 26 150 [0x40afbf61188240ac0a8ab08158152054507facf7]) (by decide+kernel)
def stopd6_40:=stops 40 [0x165030c13278012bb17820ddb2d8061a67a598081ca18f97400d9d3f5608feabf0c97c6ce15b455e83f0441164f2cc0433d65708cf8cdcb283beb5c1172556c233e33d2cc0419ae87ac421eac605cc232f585be930c2b70418867a77517e00231fa4860106bb9dd43fde08cbf022aec106ef]
set_option maxHeartbeats 0 in
theorem stopl6_40:stopL6 stopd6_40:=stopg6 (stoph 25 371 [0x8540a0556ade55ed48d412557d57f5124475a8eb441475a23ad]) (by decide+kernel)
def stopd6_41:=stops 40 [0xa6a8fd270c2cb805c20fc1d056a46cd042170c7c9e68ef68df80b3c92474d05bacf7e6864cb7410c8d2fde434778fb52f84bd6786c4d7499a408ef2afab0c7f848d11f802c0853e3e7770fe0810aa7c025e163412dade013f44859014a40c3049bc0276083769ec98a08543f00cbc4b61967830c386ef]
set_option maxHeartbeats 0 in
theorem stopl6_41:stopL6 stopd6_41:=stopg6 (stoph 36 356 [0xf7d705d30718f038c782e9844af3dab625fc43daad0f6ab43da7b10f693fcab]) (by decide+kernel)
def stopd6_42:=stops 40 [0x323814374748e9a11c007811f83c3a2aae0ae3a382cd6b9ea8cce1d155734d4e801391c02cb9458f02807e4734dac134bb8c40c031f731af8f6696fb88807de9dc22004fc91284713ec47a41b11fa18332a7c0133d1f9dfc811df55f56283fd270c2cb803820fc3a0e76024c1300010e18f9f]
set_option maxHeartbeats 0 in
theorem stopl6_42:stopL6 stopd6_42:=stopg6 (stoph 65 312 [0x1060702fd844141c0c0605f702ff8180c0bfe05f302ff9582f78176cac17ac0a06104ff0882f784ac179c0bee05eb02fd8420bee0c178c0be605ef02f5b582ef80179c1b8d05e302ef84176cac305db6b8c4175c0bae91f7d75fd7f]) (by decide+kernel)
def stopd6_43:=stops 40 [0x90d3650438e82cc031c0a30014f8345a788e5811504c1fa4e186976c21a74002a5804eb01e20987c166aae81b003f0baa80cae0e359e08172cb78153c28ee5a6c71891d3415ea9e116043163c006c87c3e419088fc312be91cd0fc0140a99f8b9e051f972cc23f0ca7c017e33f563a3d86c5ae84600f4a3e0830fd4fcf]
set_option maxHeartbeats 0 in
theorem stopl6_43:stopL6 stopd6_43:=stopg6 (stoph 25 322 [0xf66cb8307a5c464497e7974c4181c98830583060b0620b4e91]) (by decide+kernel)
def stopd6_44:=stops 40 [0x30d5e235b7e3aa69fc1808b63e0a162a6ae1a55020e9b2780b4c1f08e0071d2ce02941243f2698b8cdcb3a82fb42cda12f4af8065e40b6037c334f569a1cbcb79655404d3c1be57c52e195780184a7ead11fc612acf5ed59a3ff22fa0830ad4fa7ab2c2b241fe93860e5c006291139b]
set_option maxHeartbeats 0 in
theorem stopl6_44:stopL6 stopd6_44:=stopg6 (stoph 34 387 [0xf2a051d88ec47b57d59d64502c86a53da15a94304954fd665e5d1]) (by decide+kernel)
def stopd6_45:=stops 40 [0x293861a5cb0871d0648061fa4c305995df2efd700a947c29ec9c19ab9e0d2f92e5ae8ce581f36ae2955b618272d7438657c4eed74742c17eb1f105b5b0d9b0202cba901c2d4d58e05cc1387e051f0728471d58a9f09c0848270f093a8fd270c38bc472434d8010e3b08e7820d48fd7]
set_option maxHeartbeats 0 in
theorem stopl6_45:stopL6 stopd6_45:=stopg6 (stoph 53 331 [0xace063f02b1818ec20ab60637031d84155c0c060553031f818ec5b831b8f64b054f08301bd882a5a582a3a30438319818bc0c56062b03138188c0c3e0543029f814ec0c46014dc97f5fc187c80b49]) (by decide+kernel)
def stopd6_46:=stops 40 [0x46d82d72af000b56970d0983c6b0e2601231498de10863d00b1884c7cc04537c0185e67cba113f2e7a1e2cfb10e90bcd3e98f8cdcf125f424e185227cba013f3c39f6343214897d9c195b844fcb9a87853ec386425d2fa14f64e0cd5c3865917c116a7df2efd7e0a7d502854ae0e52cd3a1855a10f9f]
set_option maxHeartbeats 0 in
theorem stopl6_46:stopL6 stopd6_46:=stopg6 (stoph 41 400 [0x11432150c235770a8eadaa6db654fb87e59a2a1ab5a8c8ac1560ab1560ab0644]) (by decide+kernel)
def stopd6_47:=stops 40 [0xe8a3b12c85250de78516e8e3e939e08535be836143b3d31b38ae45169dc7d277cc1b0a3d9866f215d844c433d1738bf00adcf026cec173c44ea781044cfd1c56e293e8b9c9f857d8799b90155df46f4427d3d302267c6730adc00863d0af9b7e8de869c423eee08c6eb01cacf770bb82cdc5c236e0b5c33938c254015ab48fb7,0x6c2]
set_option maxHeartbeats 0 in
theorem stopl6_47:stopL6 stopd6_47:=stopg6 (stoph 42 405 [0x158bb57cdd339a67b474465889ec04046588d155a16ca85c2eb2550286650e43]) (by decide+kernel)
def stopd6_48:=stops 40 [0x13f803dc5723143d31b38ae4baa9dd5b6bd86cd7d7ed4c81013f6604bd6f56c856b8ff88be878585d398cbc9a28fc756c0afb3718c3d31978ae49f8d158405577d0433d0f0ade3ab40afaee3455ec417d20db029331978ea49f8c56c3ccbc293311bcba229c1f3c87649f8524db04b230faf]
set_option maxHeartbeats 0 in
theorem stopl6_48:stopL6 stopd6_48:=stopg6 (stoph 20 406 [0x4c440a25901246392324ab]) (by decide+kernel)
def stopd6_49:=stops 40 [0x1498619bc4648676215e8008c7e12df490c2ef117b0a7a4e3de6041d3e9e54f2683c89e3d1fab9d15cabbab8d7b09cafb5262de5530ae11fc56a80e35bc1729ec23000c60230032fb8c40c28a3d01b3b05ac3569f4f0b9d29831b38b9cbae9dd5be8add98bf]
set_option maxHeartbeats 0 in
theorem stopl6_49:stopL6 stopd6_49:=stopg6 (stoph 25 411 [0x12129c02cfb02888720144410e4453]) (by decide+kernel)
def stopd6_50:=stops 40 [0x72370a4a246fd8018f852412378da59e872d9b85854f4836e052453878b6527c10c147e1e40747fe987cf02147d1fb066a87e14963dd80810a7e3a1cb5dc2c29f7031f120b3d9cadf6041d8f411cf0a4b1eec0429c270ef40a4a03c28ffa0263e15f4dc68a5dec1087ab1817398cbd5da8aeb088fd616f84c084cc65eae900bf,0x1b2]
set_option maxHeartbeats 0 in
theorem stopl6_50:stopL6 stopd6_50:=stopg6 (stoph 68 416 [0xed5d9640b1f895ca5aa62a458fd312c9c6d04102b1658a053284eaec4a11f91fc89640a65932889644a11527c911497e494ac4253]) (by decide+kernel)
def stopd6_51:=stops 40 [0x3457080bd011f86c3c2a7a08438e8add5ef4093b0f878567821d5b2bfc66e096b857c132cea0868acb61e153d04e1a77a087d8f8cf4108147cbae8396adc2928997abc53f058a3b20db02920997abbd1fa260218cbec27a47e78132f609da64f6127e60b7d9111d800a4a7ed072c2929df016c68bf]
set_option maxHeartbeats 0 in
theorem stopl6_51:stopL6 stopd6_51:=stopg6 (stoph 49 431 [0x53958c92150281eed740a48794ca0512cab4ae4414e08893e01450c816ca4bb90]) (by decide+kernel)
def stopd6_52:=stops 40 [0x7813a6b067900b9c3a69cb4102b5d3437ecba69cb4112147e9a5d97083cda7d08c77e30d2bd06e946ba41d47d0629674d3ccb2e934cb383f268061a67a5980843ed74f2e293eda4fc1728ec10c65f913f4c9884f43c2e174d63fa021d59f45c3c266e09a5c50265cd55e615f61b8218e1fe987cf02147d1fd066abf]
set_option maxHeartbeats 0 in
theorem stopl6_52:stopL6 stopd6_52:=stopg6 (stoph 35 202 [0x37181b9c0dc64e57d795e0dbe8c744cf8873741b6c0dae06db0335a301b6c25765cf374]) (by decide+kernel)
def stopd6_53:=stops 40 [0x134b40c051f398440033543f0d58a6ba79f1be0883ec5d30b2e01708149c3a1d9056a37e014d3c75281d92de2d924c9efcd4c29ae97652f84bda7e214b741119517d632130406c3ceb1a303b2cf4162cf3f1c3459c7c70d380bf701eee046813400a3874d3968218e9be9974f1a14e13ad]
set_option maxHeartbeats 0 in
theorem stopl6_53:stopL6 stopd6_53:=stopg6 (stoph 43 441 [0x2572818ae29bb1882b18050e463cf0689e2d128454e57a948fc12ab91532424]) (by decide+kernel)
def stopd6_54:=stops 40 [0x37c534f2a98efa809a7837d2f82138b5d2ed8a4fa803b287e2b559e0875ac5d30e2f2166c014107e1d071acf040b955bc029a78ea503b24de14772d3a3845810c68f019051f0f901c5f84600f428f87c3b28df91c0a1ba38470034782b8e8e0b36af5053673d093b9a6a74009c8e0165ca2c781403f239a6028feb]
set_option maxHeartbeats 0 in
theorem stopl6_54:stopL6 stopd6_54:=stopg6 (stoph 64 448 [0xca76b53d4f67734ca77b5d429e2d967834f169e6d3d1a7ab49129ead3d9a7bb415732a1453371e6e86050287208eae868ea4574248ae88f3744ae50527b]) (by decide+kernel)
def stopd6_55:=stops 40 [0x339607cdab8a55ad84e4535d363a15152f8e8582fd63e36b6ba20b6b61b360404535d57a95f3d29adac702e609c3f014f8a042b8e88ac228fac34f84e04241387849cc7e93861c5e23921c6c40a71d16d8051f84d3e930c2d7051196c05a147c05b2114f823d2a3d966021a3b5d3d1afa2fb14df]
set_option maxHeartbeats 0 in
theorem stopl6_55:stopL6 stopd6_55:=stopg6 (stoph 26 442 [0x120e26385ae838b8e26839b81ccc0e56072f578395855e0e4e92350723038f81c8c0e3e071b038da5d]) (by decide+kernel)
def stopd6_56:=stops 40 [0x88ac10a8f7713b8005ab8bc22b71409973557b98007c378421415b8a57a00aaa88481094fcc26f10bb16d8843d00b18841187cc02659d700875974482119e97750f52293e8ea4221f9815f0f8dc9a2010fc22b79c3916750838467a47543d38a4fa1d90887f39ab841c535d0ec9645f0a7b273570838a6ba1d91be089aa28fdd,0x20233d585f]
set_option maxHeartbeats 0 in
theorem stopl6_56:stopL6 stopd6_56:=stopg6 (stoph 72 462 [0x134c9249d7050b45f78c6aec0b2ecacab1936f3ddaecbb2b2ac62112c894114dbc4fa706324bf250910e6ba2af581a15ee81557cac4d]) (by decide+kernel)
def stopd6_57:=stops 40 [0x2c6825b1880bf903143a283c1634de0c5609ac017853f57f857e8fe0c5075a02c60ad40ac4b780062b2f0b1a096c920216778315327d685f887d22faafb0ffb95bac55e09536719ba04047e83a532ed045df5bda2ab977d0d8f5a9dc11ead17f73370b0b06d2114582810a7c7aaf94fde08ac7e2cdde08ac8ee10fbb]
set_option maxHeartbeats 0 in
theorem stopl6_57:stopL6 stopd6_57:=stopg6 (stoph 54 468 [0x23d83b9807732bfb0fdd051ec41dbc7bc1dbd656b55f5b259b2c949b2a57c28095f3ec560ed62be405583b3819]) (by decide+kernel)
def stopd6_58:=stops 40 [0x375227d089f822f3a6f09fa7d34319784347e8374d123e5eb051fd30fd7ce8374233d20ea1794427d3d78c46f08c00ce0c045b2f0509663c2cf3aa4ee0a508abc18a913e844009fbf796404af82956f24fa2c0c7d858cb34f24f97b2f18314b1f27842fc4b65900c5068adeb010fe0018a30faf]
set_option maxHeartbeats 0 in
theorem stopl6_58:stopL6 stopd6_58:=stopg6 (stoph 46 477 [0x1213ec98ccf99f572be33d84502b18d12fb3dfb92299648bee410655d5824fb]) (by decide+kernel)
def stopd6_59:=stops 40 [0x1085c33d09ca7d05fb01eee19e896d227d07b935d011017e5f89ecb26f0449747b00c3413f67a25f27ed1c32f1b6a09ec626f0c4a06c53e9e68c5e69958260dac6928fc030d04358f5a02b5979ec4beb470cbc6da827b249bcbd29f4030d33d44c0499c1f36ac4fde7da23f2c118faa1ee0dd0410f9f]
set_option maxHeartbeats 0 in
theorem stopl6_59:stopL6 stopd6_59:=stopg6 (stoph 55 484 [0x15e2502ca71885002abcc696d4569c575d55705710a0539f3e47c7c95e1155ccb35eb6b5e23dfb72fbc9]) (by decide+kernel)
def stopd6_60:=stops 40 [0x739439697d30adf10857a005ba8fc1b7897d3db8ff8922fa7b50ffb9c337584ac43f12eb857ad160e87eb11297836dc33d1b68443f68e18f8db4b237f0050b0018699ba23cea9c2b7e04d94044045a7e0a14543af4ee0c97083d98447e1a54deb197b463f09578254cce118019f186985eb48e0fbd]
set_option maxHeartbeats 0 in
theorem stopl6_60:stopL6 stopd6_60:=stopg6 (stoph 50 484 [0x4758a6c85f8ac15caf07af17ede65f7bb760f5e2fa17dec7b4be05f04bee5f62a50153507ab2aa97dca0f46af98c]) (by decide+kernel)
def stopd6_61:=stops 40 [0x54ba859d3d0e9a7508c00099e9ed57d8c9d4030d3352ca40099d4231f6a01869808a33a80672598097c823ca33884600673798698898fe904de5028914671047bb6bab0f4f561a9f499ab7411ee5b6ac2cbe8067a89809b6946ea4b108ecff9]
set_option maxHeartbeats 0 in
theorem stopl6_61:stopL6 stopd6_61:=stopg6 (stoph 121 492 [0x900b140b747529622e88471d8c74974628b0741d72c6092459e725832ac5cb1405765dd0589220251c744755c64c792e81538ac103a738f1d12862ec63b248b158088737631]) (by decide+kernel)
def stopd6_62:=stops 40 [0xc5cd2b7400995c031b0408f55b00c6ef30d36b7e5826b6801de48f9cc11f052fe04689bd1282300020979f179efc227eb171fc2200174a7eb151fc11ef56f5898fe2bb2ea619ac4648c4ce5e6216eb1622011e98c4ba8b74302fa2155d5a2fb393aa208cf4f6ebef0c4bd]
set_option maxHeartbeats 0 in
theorem stopl6_62:stopL6 stopd6_62:=stopg6 (stoph 91 494 [0x231d07eb3a0fbe741f6c16dd1128e3a2e83f381f8ce83ef8741f6c188e83ef807db0bae8880c63a1cc1d007d700f9e7407cb3a11c740538e80f8e75d5720add741f4d2ac15ba21cdd]) (by decide+kernel)
def stopd6_63:=stops 40 [0xd351a0044b427635939f564a3f8ec5a21f9862f119218dbe74431f07db1d30cde42bb00de885f70034d5f5918ff381a6bbac847fe0808c00098f985dd63e5f40034c5d27c3e08f8aafac743f9862f119218dbe74429f07783ec01f1d58d8ff80df07788557722b8fe0ef9cbbac64fe7c377]
set_option maxHeartbeats 0 in
theorem stopl6_63:stopL6 stopd6_63:=stopg6 (stoph 81 504 [0x7f70115d102bc2ba6534a46ea3ad75d0197007f33a238d751d6c63a29dd175d8c743983a9c07ef05b740bee8471d0174975d07eb48ea71d]) (by decide+kernel)
def stopd6_64:=stops 40 [0xc2d98077209f10de4f965ec1f27126c002ef41f158e4e220ef40265ad440b7587c9200b2d43dd00995ea205ba87c93eacac1b247f2f69044002bd4fd6520d723ff21eba1a3372f792015ea1de4687331c9a5b80d020fcd47269df4086ea7c7415e944ee5ef415e8bd80047943e99e056868c2f6a013d62bd24fb]
set_option maxHeartbeats 0 in
theorem stopl6_64:stopL6 stopd6_64:=stopg6 (stoph 76 510 [0x2862544b4c2dc48b2296d89d9a28c725c4cb5e2b873bb5ee82bbae8945216a765dd22965766dd979e16597f0ba5d2dbe2baa53cae89421591d11]) (by decide+kernel)
def stopd6_65:=stops 40 [0x2130212c7e930c31788a6c00863a60316abaccc7f9c18b5dd6621fe130212c7e930c31788c6c431d30adc00867a617710bece2ee898081f2c7d65e4fcc2b700de885f701063da2de7cd1f41e20f9400062d8f97c4b783e4631e813e9003c18b3e3e6cb1fcbe25bc01e07c9f0f827c17af9]
set_option maxHeartbeats 0 in
theorem stopl6_65:stopL6 stopd6_65:=stopg6 (stoph 71 516 [0xa2509727dfdc67ddda7fdcf70292c25d197ddad6fb81ebcfb9975e412ba45763f70303740fdc34fee1db86014646d80631c0c1]) (by decide+kernel)
def stopd6_66:=stops 40 [0x16767f59c8f6110027e096f944254f67d117e0076a70f9dacdc1f9866f20dd80092883e7ad08b4023f092885f445a3fe04689bc2220824a7dac6de04232fc1136d2f8447bd008697d448fda0839a8180a447d04fc25182f9a1b827e1307cf4bd0009f09b9f9c9f3cbe827c404dcf9e411f353e981d9a6eb357f]
set_option maxHeartbeats 0 in
theorem stopl6_66:stopL6 stopd6_66:=stopg6 (stoph 82 517 [0x449732c16bc42c965d4b45af25d32287232e1c92a59197052d792ea5979724644507298ad61226be6ec762ec64318e7b8729821063bf7]) (by decide+kernel)
def stopd6_67:=stops 40 [0x2502287ea6371789ccfa6095f5a68fe5f53dc54ab4b4f660b70f18847a012f2ada2d25168e85595bc3dab380094a7e55b1fc3da1294ee2a54fc2537917878f023f094a25bd68a3f84a4b2deb430b411fc14a412904b7acfc15647f152a7b0f180676fd6129388f60010edcf8facf43f9866f215d86f4433d1528047e1bd10fd]
set_option maxHeartbeats 0 in
theorem stopl6_67:stopL6 stopd6_67:=stopg6 (stoph 86 533 [0x4821e53282c8550b25d29ae9899168b32e451dab973d92f2e6515c92ed31596f7720bb0282c12bb4ddab97f7192f2eae44bae498f1581fc78ec0a259064]) (by decide+kernel)
def stopd6_68:=stops 40 [0x7af00193404253f309bc42ec45e8f4132bd5e04dd7c882bca7d3eb829d01113eaa7b5a897e0969e9f7927584a40d18dcb2a3024abc86b37821cd445e012dca0863a8280d2e019aa2602a0aebe8c7cc359bc10e7222f00a7621bcbf4e3339a06b30101c4e81c6e212b4ec61a8f60966e50028f1393]
set_option maxHeartbeats 0 in
theorem stopl6_68:stopL6 stopd6_68:=stopg6 (stoph 121 550 [0x49aa659e28ea165e65c48a859104354e5eca0282a9b168a6ba785d2805918c129160b2f32e4fb572ecb817dfde0c8bf81445ce0552cb97019197128ecb914765321509725e65e5c0a0250641044b822e884b932c1]) (by decide+kernel)
def stopd6_69:=stops 40 [0x4c9b6a44082a643e9809ab5a922aea80ff001353e3d2455d403fd3ee051268cda0811ad74bf28f6f30d2ed0858209a9f174037a20fba9f4013750ff0281b2d1826e82247cd67db4cbcad547d1dcb443f306dc037a2bf10bead4c7fc08d137a2504600042053e2f3ec844002fba1f9836f094f4132d6af026eb7200415e4fbd]
set_option maxHeartbeats 0 in
theorem stopl6_69:stopL6 stopd6_69:=stopg6 (stoph 58 562 [0x9f34388b7adcfb7add7023cd9faf41e7c23cc0b7ad4b3f5f6e67dbd684779bd695e5b8ab08ef2b1075d15869dd78dd265cf791d]) (by decide+kernel)
def stopd6_70:=stops 40 [0x4674fa7df18a7530e6b20939c83fd324009061cf8f41fe9901872fb818d15b422249da7f02636de6a51a769090926e24794f208536db43ea9f4030d33d44a0ae8262f30d36d7e682046b5d2fda17e51ebf3421609576930c2b74c215e800c3a3f307ba610be861c7f9cbb841cbe824c90fed]
set_option maxHeartbeats 0 in
theorem stopl6_70:stopL6 stopd6_70:=stopg6 (stoph 78 573 [0x122ddc6d7e7f5c30cf8bb8daf771aee36bddc6995dc687d0b31e21fb84d90fc0a07f188311c16c8a41d67c75c105d96875721f572191e2df344cf891e31fcf9f33e738f]) (by decide+kernel)
def stopd6_71:=stops 40 [0x9d4078a7a0a93b53038d1c4c7e745b687d00cf410c6db617d5b5a2da53a8061a67a898085bedb56ce87e54fa119e82213b6d5b2a1f8cbebf341265ba3f316fa7d5b1a2d8516be8b5d4f5fb4802bead6d16b2993a9f845be8fafcd043236bab572fa019e826db0130bacff5]
set_option maxHeartbeats 0 in
theorem stopl6_71:stopL6 stopd6_71:=stopg6 (stoph 54 578 [0x79ab10c40b318f3ebe7e3e3e48a1e501f3e39f11281c8c7ce7ccfc6267d38e7e48f18f9e7ae1871]) (by decide+kernel)
def stopd6_72:=stops 40 [0x13061d0fd21f4d0467ad17d0a7a4e4eafad08db402265bc101169e8285152757d6846dafad00c0a0b017ec087b01eecc8cb4c369b6d08c00cf7e30d28103558fdb5116e29193e8057a80136d5b7afa239408aa7afda0af4cfd]
set_option maxHeartbeats 0 in
theorem stopl6_72:stopL6 stopd6_72:=stopg6 (stoph 81 585 [0x7391e2958e7dca21abcfc179de26e7f3e1cf9f4e2f1344ca650cb9f0e53190e40f239f128720714287192f38f76db9fcf8c8723cc3862bcfa04bac2446631]) (by decide+kernel)
def stopd6_73:=stops 40 [0x2dda2053a5bf23670888205b9f3580169a3eff4fda3fbf3d448c9dc033734a9d0026ce0e34ee019b8218d9ec2ee0c14f72862f305b82f53c859536ac61fac233d5887eb5f5fb423a5f6931f6a619ec46484cce5e260c3b0fd22f5f3a00233da486132ea1877d]
set_option maxHeartbeats 0 in
theorem stopl6_73:stopL6 stopd6_73:=stopg6 (stoph 115 596 [0x25d0a0c510c4d36fda18620196f25c4a1fbb2e184cb8ad0bdccb805911745631c0cdc452b15ac46333e1862b32e7c38ccf9ae2846ba173e25529cf39fe7d7cfa739f3f9f1cfa952b002886af3ec59629cf39f]) (by decide+kernel)
def stopd6_74:=stops 40 [0x2ddcbeca046adb045e945fc0a9e11124e97f8134f0fa82352f97f4f7348b75219b88dd7d3f78ff38bbfc5042c62cf047f145f085e069e7ef26f08882247e961f52be15d085823e279866f20196cec3ea2fc037a0cb10be95847b088f7a010d22dcc82024df4fa45b27e619bc86762180fb00cf442fb8016eef]
set_option maxHeartbeats 0 in
theorem stopl6_74:stopL6 stopd6_74:=stopg6 (stoph 59 602 [0x455475197aedf3b71896a05af12824522d795e3cd5ab0e4530ff5870f588325c4fc862b732e5f90649725c]) (by decide+kernel)
def stopd6_75:=stops 40 [0x34c44c7f182090ab99a244793e6b3fb824be013d045ff4fa1f53faaf6d0b8cfd0fa9a40575a27eb7b07f31fc3ea9ec0282ba68e1f1d8b8d3e87d4d3015d68abc91fcd1bd6302e6cbc61e119dac4de619bc8676215e8008c7cc2ee217d9c9dc14ec088b5b08c00c7c62cf0471adade411af7]
set_option maxHeartbeats 0 in
theorem stopl6_75:stopL6 stopd6_75:=stopg6 (stoph 40 609 [0x97403f4e7376d920e8062ea6a99f7289658a254cb605cfd7895356f1c]) (by decide+kernel)
def stopd6_76:=stops 40 [0x1b547fe49f503462f8ca056129e60939983fcaece087390e380247c760ff2f621bce063438dac6929ec61a098bcc340c16d61c746c12b33b3049ccc1fe97600439c9824dcc1fe5ec42f99581847b44a68dac8f69ee54e6e630d46b7e2e500047e96e86e6cd7280023f0d846003661212578fe3]
set_option maxHeartbeats 0 in
theorem stopl6_76:stopL6 stopd6_76:=stopg6 (stoph 148 616 [0x84a6b6559722bacab32ffaa8aaeca2acb0aa2ab1ac22d7b5a2515db0c48b08b4ca48c20d90535706b49831bef0637dc2382848d7158a17dc3560512ebbaeab152fbc36d91295d0e452fbbb2efb8a5062bbeee5767de3e0a9c6153dfde4b0437ddd0b618cb164a98722eca618cbabf808114238e818883f25d]) (by decide+kernel)
def stopd6_77:=stops 40 [0xd2d44826ebe44061d1a110924083fca7d096a6f303b0c0b814301b0c0249a1f359a160a0fc61e49cac58289824d021f178b051237e032f187926ab08d78b051bcc393c824e560ff52f10d5a0023879824d9c1fe5bc436d0f9ae70413966d0a0b01ee0a7535847000445aac91b457582121a3225afc8ded1a7ce0448fe7]
set_option maxHeartbeats 0 in
theorem stopl6_77:stopL6 stopd6_77:=stopg6 (stoph 70 587 [0xf7571df699f0282cae13ae09c757bbadcf867deb6fb85039eb6fb8501838c0d7f109bf7bc884ffa427ec184dd840a13ee09b77bc84fd904fba52fe04d9a427ec135e0284fb809ab4fbcfb870e365053]) (by decide+kernel)
def stopd6_78:=stops 40 [0x340569f008d786fd621a26fb40842e7d9d7061fc10bb521f1b4a138d5b80306a1f92270b33305a6e609088f560b050fd702c22d9866e7fd2f402dfd1fd24de213b0c3b0abe0ff67a7fb43f096b968d2da241376b91018763a110926041fe58f425a4997adf51eac24abc00b050113f0c3a157c1febe9fec3f8467a12d2420fed,0x12e151bd0]
set_option maxHeartbeats 0 in
theorem stopl6_78:stopL6 stopd6_78:=stopg6 (stoph 90 643 [0x3a31c0c465fc566bd3f21cba733e2322ff8c40522bd6d0c5fe25031885b39f91cfc8ac839ff7f7af120f6eb99fe7f712abd148d6be0d6e7ded6e7e333e2958152152a56baa30f379f3f9f62aea8964]) (by decide+kernel)
def stopd6_79:=stops 40 [0x83a24408284350fa08f09bb5c80401b1e823c26ebe44200d1f421814ec09d99dd270c359823c439c983c025d9c10de46922f60e70479c1dda7198c45a23f40097b1889c53ba4c30cde22bb00de884fa1180010754f8fae2c7f3ff93f28a00cdc10c6cf60bb801229c3e3b08b723f87708d79395171240970eef]
set_option maxHeartbeats 0 in
theorem stopl6_79:stopL6 stopd6_79:=stopg6 (stoph 17 650 [0x89ef1918340bef3de25909]) (by decide+kernel)
def stopd6_80:=stops 40 [0x5e4348310f0c953d835c125f005f8aa4126f004e74fd71e1fc586114ee930c33788aec1d6219eae345f8008c7e92ee217d0a7a77040a76d751378080a7c1d7413e804fc12df0177942d147b30adc037a217d8c9dd0000c09f1b939ce23dd261856e00433d30bb884120afb3821af7]
set_option maxHeartbeats 0 in
theorem stopl6_80:stopL6 stopd6_80:=stopg6 (stoph 21 652 [0x13ceddbf76c0a259128059b69fbfb829c]) (by decide+kernel)
def stopd6_81:=stops 40 [0x153977fcccf281143ec73c3714ee11f4eff1d6c01ea9cc2569d8c345ec00245c6c1ae096dca1c5a7b5cc8443b5d0945cbb0bea619b845c8013a51f848e221dc253d042b8e8d2da5c137739403a802e55808cf4696a5c1376f28072fab847c3e3d04b934f7517229bd7724fa80523f418ed867a49f007a01f85e54e6e62a75cfb]
set_option maxHeartbeats 0 in
theorem stopl6_81:stopL6 stopd6_81:=stopg6 (stoph 50 656 [0x1205114c4463829c10f72de6dabfd5f790435c675ede54ff21ee5e5c12872fcedcdb]) (by decide+kernel)
def stopd6_82:=stops 40 [0xb445ce8ee0b14e60010484f82e29dfc50f99c00dc51f5cd87f00cbc53bf999d1047d978c3537847d834d52f9409a3c01b707a8c5ce090129bc0090d011f4fff1df601ea9dc69a8fe500c87c7cdba3f802fc54e2434ee11f27f2bd24f803ccbfd0effc24356708fb17ca0078fc3c54e091bc01e66fe8bb8207aa99e5003c51397,0xc0bb8ef4f3090]
set_option maxHeartbeats 0 in
theorem stopl6_82:stopL6 stopd6_82:=stopg6 (stoph 60 662 [0x3ac2a2eb1a8e8e89eb2ac62fee8916339543971745d8c5d0a73053980a6b4c605378299ce814de0429bc214d674429ad2053384299c214c691]) (by decide+kernel)
def stopd6_83:=stops 40 [0x1f81628d612b61f84e0425c3e93861c5e234dca10d3a0023ec3e61abc45b72842ae80043733e1f1a68bfb433f280032cfa6c115851ee130212cde22b307a8866a37545d08046f0977887983d442ea3750c040f5688b9f1dc1629cc03370461156700cdc103d44867cce7c326f11598010cd621e612110f5]
set_option maxHeartbeats 0 in
theorem stopl6_83:stopL6 stopd6_83:=stopg6 (stoph 93 665 [0x52fea6a151675d0a8f054390ba206eba05479555d10a8b05439d5950a833a2da81506757d58547429fd6d7f0a7f053d829dc7b814f6f7029dd2e12e220bdf5d3eefdfdcf71911112eea52e3a89707631d11d]) (by decide+kernel)
def stopd6_84:=stops 40 [0xddd861365f4986193c455600432d1bba184d6f30b3c45ac42da80d59d0169b4486a00cbc486b9c53ac15ae130213f9978ddd0c264fe930c33788aec00867b096f30bbc45ec42fb811a2df3967162ad739101abb8b14fbfc80b4fa0053a8fff052d3782c423ebb]
set_option maxHeartbeats 0 in
theorem stopl6_84:stopL6 stopd6_84:=stopg6 (stoph 61 676 [0xa2525c9f73dc54fbeb888473dc417beb9ee7b965040a2556459f7564fbc827bc67b87bfb9ee229c]) (by decide+kernel)
def stopd6_85:=stops 40 [0xbad1fe71ee0c1083afabab1fc1b689081821055f57523f85ed7b5d383053bde43461746f1dda81cedb90a4f706098553e847d6e8111dc6ea8ba54de1204253fa4412b1189508f8de217612b44a84c203d4f650013e884e39849f984de217611f4f501e9f6509f441f3ce04689fce08fa6eba377]
set_option maxHeartbeats 0 in
theorem stopl6_85:stopL6 stopd6_85:=stopg6 (stoph 77 681 [0x1d6118eb0f5ebf73dc639eeac238ac1e28211c0fd239eeaf8aea960a95c67b87252fb8acb89cbee05d762d174ae8e5d74c239ee25f9287b9ae4a71d]) (by decide+kernel)
def stopd6_86:=stops 40 [0xbd0321fc04063e0e35be827d0031978415378055e7a02e7043840d37802fcc37013b8440061943fd40876d6817388f60e76dc7769dc19e0e763b049b5e1b7043a6f40aa7b149ea387cd634947e2930dbaaf04998551f8a4c36e8de619bc86762180fb00af429a213ea04c5f8056e7810534f8cf498615b8010cf4c1ee0c110fd,0xa80875]
set_option maxHeartbeats 0 in
theorem stopl6_86:stopL6 stopd6_86:=stopg6 (stoph 28 684 [0x3dab12afe059028c89af582b57ef2fdc4439fe4c6eb27f]) (by decide+kernel)
def stopd6_87:=stops 40 [0x218cbec27a47e78132f849f982dc126211e800dba7ed0c9c36e9df02342fc127391ba220db8246f7d5ea38a049a06d1d839c36e8fc12642943758c0b9821d97aed51766111fac2df098109043b2f5d893fa4c30cde232433b10c07dabd00118fc25be92ee217d0a79021d75ef7]
set_option maxHeartbeats 0 in
theorem stopl6_87:stopL6 stopd6_87:=stopg6 (stoph 46 686 [0x2082171805d742c4b24bb02c63b57216e2cd6216ad2b358144b2129c]) (by decide+kernel)
def stopd6_88:=stops 40 [0x1e8070fa5c018750fc1aea6c230005ed9d8e1d3d848d4d846006561196045d881762055b584600d4cec2329ef5226d64eb4f7a8136b08ba7b0031353b9c71b9987732103e9eef30d0544e1f35a44fe823d04312bdf560e7d470f8edd0c9d5b86dd132f5dca036d1fa07581b704cbd76e409348bf]
set_option maxHeartbeats 0 in
theorem stopl6_88:stopL6 stopd6_88:=stopg6 (stoph 49 691 [0x60a7aa0fb9fa8ad466bab24c685b8798cd70e1c03e08ea24b925b445b811458145ab9]) (by decide+kernel)
def stopd6_89:=stops 40 [0x9c1514777d58a1d82a938cec6ea111bac40b997e12b14fa1dc2337140b84ef38e66bbf30a6e27f676fab05da8010ad4ee119e8215c744fae13b4e35c885deabd005634424084a7e6137885d871d1e89f584ed3820f9e5046110fce08f87c7a8210081a4844fd7763f8c341969eea206537f24fb418ed8500f470f9f]
set_option maxHeartbeats 0 in
theorem stopl6_89:stopL6 stopd6_89:=stopg6 (stoph 117 668 [0x1466babd70b134b858bbda5620162e4ac558616262dc2afd192e15cee55742c3c18585bde5857180b072411a342c0c845b88055da335c2b6d3f857f82bed25e70af729fd0857582bcc15be0aef0080a702bac15ce13e92a11c0ae30815be0be9aa6b856d82b5d650b61f567b97e95745d6b2e055b839]) (by decide+kernel)
def stopd6_90:=stops 40 [0x424bdcc1376b9004f163dcc1375f2209e287d30d2e58438e8324030f985ae5842aebe5d51abc270212e1f49c30e2f11a6f30871d06b8051f30b5c10865db4c3e0814ed3600152c03c527c10c70fc8cf4a3e0963c034b9e0450fb1f302f51e4c05459ba0945f8010cf4c0545774128fe217dc0415168ef]
set_option maxHeartbeats 0 in
theorem stopl6_90:stopL6 stopd6_90:=stopg6 (stoph 51 671 [0x58d82aac154e02c9c16460b27086164e8c0b2305b8fb10b1f058d80b1f0058d817f0190448c46383ee831f7f723f7]) (by decide+kernel)
def stopd6_91:=stops 40 [0x9daf682f2d482d5bd05e3fea054ade82d1fcc3e3137833c34687e03532f08ca13ad065281171880482b4de013f043155bd0523f90b50246afeab0b7af2c2f247f3c61f4de42d4091fa57d78e178a3ffad483c1194209c12065247822e9bc246bdea20260bac19e0bd5e5786775e08107d223e98cd08fb7]
set_option maxHeartbeats 0 in
theorem stopl6_91:stopL6 stopd6_91:=stopg6 (stoph 49 711 [0x208a5622016864ac2cfc059d82cdc0166e00b3302167e0b37256c2cbcac2cec166e0b2b0599802cbc67c2cacac110c9]) (by decide+kernel)
def stopd6_92:=stops 40 [0x5421fc246c7f52265e4eb088fc2467d82c475ea73c232592fbf3ea548ee12308c3e0cf88c7611801978465842fd4d3c3da0937844003294042fc22e11957dc08b865d3e8464df041974fa1234f60cf00cedfaddf7a8136b08b829d1ec77e6005197af3d179ba91bc00c4ca1f1bea068a6f091a7b06780677a8276eb]
set_option maxHeartbeats 0 in
theorem stopl6_92:stopL6 stopd6_92:=stopg6 (stoph 37 721 [0x4d5ab0562b41fb76f56ad7f1280165f543ab02ab90e205b616c0b27b]) (by decide+kernel)
def stopd6_93:=stops 40 [0x440038b4fd7ae3f8e1c227ebd51fc020d53f5e985e88fe33b4880cb97d419a824611749f08c00cbc162bac2324f369e8314ce118019790bd811959e117053b6b781170cbab680d4cbc232811718aa10529bc007b5978a8752023241ed08ba6f088013f0589f6119279a5fd48314ee42f08ba5fd41974fa003dabf]
set_option maxHeartbeats 0 in
theorem stopl6_93:stopL6 stopd6_93:=stopg6 (stoph 49 725 [0x3dc0b2ea1d5ab956016ddbd58957fc29164ca1d34f50e987244aed814255cb964a9c56059190]) (by decide+kernel)
def stopd6_94:=stops 40 [0x917d5f69dd7d63f8241dadebe93faf9c3b8227b843e5ebe50ee0886210f9baf8c3b8456e1d779c9ea3bc1075c61f33a0e4223f1c3829d3d9884227ebe11fc12f7d1f510463ea92b829d81116b6114f8218d3fd25f3c0953c219b06bc45b6089e2afaf742f6c7f1cea6f0f482187d3d7b23f87a7d25f1ce96f0f49e59e0906edf,0x702fc356]
set_option maxHeartbeats 0 in
theorem stopl6_94:stopL6 stopd6_94:=stopg6 (stoph 15 150 [0x25fbb72ed896f110411]) (by decide+kernel)
def stopd6_95:=stops 40 [0x230032fc8c0a1b6748bb415c6ce0b35dea2cf193ba004cce019b8228cce019b8280b9c20648943d8204132d6a00c46c7a08104caf51062347d08c01681027cdd7e23e8f05a21f9866f219d88603ec033d109f42300020cc9f1f5f787f08c00cbed02187ccf60223223f30cde22bb0d58857a00c46bf]
set_option maxHeartbeats 0 in
theorem stopl6_95:stopL6 stopd6_95:=stopg6 (stoph 26 736 [0xca34fb4dc4a25493753805902c93e37de3aecb9f1bef1]) (by decide+kernel)
def stopd6_96:=stops 40 [0x4d2d0088d4c107a9cc50622347b08c00ce4d301369b8c40c28c80c1b88a0d03de5e4d36bb8c400bd57308c00ce4d301369b8c40c28c80c1b8888c2da9e5a16f0f2b0222c1b59214126f8c9dcd2a7400981f33844009e825b6e22042890017af5]
set_option maxHeartbeats 0 in
theorem stopl6_96:stopL6 stopd6_96:=stopg6 (stoph 231 740 [0xa0fc6282bcf99f22a15ca52a1899f14b1896b0e5584e7c914a2e31582d6b0c40fc57188319057533e9ab04132746872096b102abcf84894715c49572284714a2b15c332c88c70398c95790229ac57ce678472630424961a1c880522c78a5c4bacca4b929a38ae422a7046381e7c48f229cac86231c0e567c9058ac16906271c1,0x8f12914311d2492753d808db90d08e75671c0f3e24a12]) (by decide+kernel)
def stopd6_97:=stops 40 [0x2fd810f66465a612158914099335846660ae363059a464e6119985a5b19a5468013630b4a6b34aad00266b08c00cccd301146c60b54139ae609d4ec1529ac230033334c0501b186b57322ea7b34cac12eb141dc63334dac134b401ef6e6bf347622334c0feb]
set_option maxHeartbeats 0 in
theorem stopl6_97:stopL6 stopd6_97:=stopg6 (stoph 247 746 [0xec83d8803f75061fb18e7381fbc0c3702561866f61ef3dfce185e0c0c337bc30bcac76303108e7b10100c270471d031418560c231edd00fc0c2703a183e00c630308ce860f95a0c1723b50c0306c17be0c170182649c56181e3b54185f982f6c9c0bd7006180e0bd300618060c0b05e7842180e0c0305e5863105ff80bfb7b9,0xc3f03a84302c177e5b1a22b8863580319c182dad10618ce4e7bd6e68618c60c5f0062b8312c188e35ba17d60bbb06318317c20c432b0316d18dfc663b77581866418ae74314c189e0301c17f64256d16f6a0be705e382edc2b0c0c2f062580c47062187430fc060182fdc963570685f182ecc84ec60b1d03]) (by decide+kernel)
def stopd6_98:=stops 40 [0x23333a008e4e62560e54b9cf02fda9c10fd539d032f28d1859946708e000450fa1a54e78102d4fb3ee1dc6a241399e047c67f4514f80b4804e93f6de927c002a580409d62f68cce11c9df87000a01f83469c35a7811f19c00f14a1f0ed632b05aa820d3d99ac408ead63c34e668232b689adf5611b58004c0fab]
set_option maxHeartbeats 0 in
theorem stopl6_98:stopL6 stopd6_98:=stopg6 (stoph 160 777 [0xf4864580c873b3ef9ac5a12c3de23a358b650e9eff7cba19063de19061f7ba5e5bcbc396022e863f80bcdd25894e6aaae8818fe7422ab74ca9e8420c7b2b10c6f2b3de063daaf686318317c018ce0e31062d938ad3829c14f8d020c332b00c4f061d830dd2a5489a714cd53c0c770639973a14f0c6f06018864185e0c2434e21,0x193613eec864da4325c3a19067619260c8]) (by decide+kernel)
def stopd6_99:=stops 40 [0x62b4e73d61d1d56463384700050dc9d07e7982d5418a5478916d9d7ee9bc202bb4f0bc5b3afd537831cc78104c4f9acc4e2ee12e3538206fb33be5c2181667816a7cdc7c21dc1281660df667a81193889d150816c740df5540fbab3be5e31e087c093c5ba03cb0f89e307452ba0313a3bc634c159d481a293c63c08fc7]
set_option maxHeartbeats 0 in
theorem stopl6_99:stopL6 stopd6_99:=stopg6 (stoph 141 737 [0xcbf018cef67bc330c196e0c32ec1bab1b65866182f0c32fc1976f78e87383432dc9c9c1a497ba82f0cb72765a40d58dbef9765818c64e065981d4fba19360c5f0657832ac19660caf7b00c97065589b9b1818b61d04febd68328c193e00c573b2f1818a600ca73a20ca30193e0c4f085d18a19aecdcd0323c190e0c4b05cf9d9,0x2f0cd7066ba8068669bde199e0cd306679d481ab134332c198e1176310c6b0618661832dcecb97ef0]) (by decide+kernel)
def stopd6_100:=stops 40 [0xa11cca2372e58cfd3f2ba87700433287c093d1b9e580b53e27dc8dcf0c5d29c235eb137e465a618d4c03d31f31a98cd1ec018c58f922cbb80f4c7cc6262f4f7e8dca9f42136fc362a0023d63e4892f447147b15598f342439f19c49ec5e0b558f041a79f93893d379e1e1b672a0a6f3c62d6cebf926f08e003cb4e0b20fd4fe7,0x420]
set_option maxHeartbeats 0 in
theorem stopl6_100:stopL6 stopd6_100:=stopg6 (stoph 85 800 [0x3679a1ef0c1d9762b4337c19660caf7bb15bef08aac32ac55adb15a19b6f7d5ad0cb716f1d09619de215a19e67433cc19d6570cef067580ce706718339c19c66adbef32d8ad75d42825f7866d80cdf294337def0c9b066d8374330c196e0325c0510c8b4fbc31a8da2e8db6d]) (by decide+kernel)
def stopd6_101:=stops 40 [0x44fd0921fc00c56f6ac277c041a9689bcc7a200c7c118ed93c029f31c8269e22d1887f61678227c8494fb5afec3d82423b2f1b793f043157908ec21f936d884504a9e019e8218db6c07351f511823000415578231ba6f00843406bc621f82b0d3c8124fc2fe0ab4cf0423565e27527e08632fb0419f0bfa1f855582510430fcf,0x204e]
set_option maxHeartbeats 0 in
theorem stopl6_101:stopL6 stopd6_101:=stopg6 (stoph 23 246 [0x3da7745d095f067b87433ec219f610cf7067b85d95f2bacf95]) (by decide+kernel)
def stopd6_102:=stops 40 [0x426a7e1a1413486253da1344fed363d808e1e1a1609a5758c0c4b16058ea9e84b30218abc9fb610fc1526bc03370431b3bebd8549dc113ed2faffd0fc2ff69d1cc7ec204b1785fc23478227d8c3e9ebfd0ff498619bc46486762180fbc8cf4462011fc85ec42fbc09fdac8adc009dd1f89a722f68495f]
set_option maxHeartbeats 0 in
theorem stopl6_102:stopL6 stopd6_102:=stopg6 (stoph 34 831 [0x12f35d56eab76c368bb2fb5da288bb45177dbb45e76c5df7805091d]) (by decide+kernel)
def stopd6_103:=stops 40 [0x207689fb01c21543f88c4d3020768abc621553788c49fe8c0507e08634f10392350fd0a673c10c6ce2079c86eb1817308cbd626f045b1f54b5cb0463e08b47f69ab8453e08b2cfb009d47e110027608bd8450685bb428a3f08ced8067ac4d2f9d8427a7713486853d844009f96404afb004312bf]
set_option maxHeartbeats 0 in
theorem stopl6_103:stopL6 stopd6_103:=stopg6 (stoph 43 830 [0xd1701a26f61a260d0f06858341ce86858343c1a160d0746afdbbee4bec5db09b2511588e808681a445d74af1d]) (by decide+kernel)
def stopd6_104:=stops 40 [0x470f30d9e23242eb1821b6868d37a16462e70431946f08783dd4bc3e6d9c52ac21baeb181396da26b26f08e000a3b938dad82d556708e0004e4e14155a07bb03536215d85016ce1016da1dd6ce0c75020988c3e6b485bed02bd99da34fe0c04582610346013ac07882187c5e435118a771039846e23134bf]
set_option maxHeartbeats 0 in
theorem stopl6_104:stopL6 stopd6_104:=stopg6 (stoph 29 833 [0x68fa30347c21aba2ee94346dc55f1ae9788ba2e8114be9a01a2e9]) (by decide+kernel)
def stopd6_105:=stops 40 [0x281a1f84b5ab460265ad4412a52f4004b461f17984ddeee4068d0010b68fc1f61a343d5831578018ca04224fc23a315780320a1f8467a12d5da30132bd4412a53e84b4626f0d1844fd0b61fc632c1e3a251a0452fe0315baa071a7725f96fc031418ca8235e3c746fa4e1872788e4872b10e03ec639689ad81a30008faf]
set_option maxHeartbeats 0 in
theorem stopl6_105:stopL6 stopd6_105:=stopg6 (stoph 60 840 [0x32edced9a9a53ade28ef743289eb4932cd0d746d3682085b4dae8bd814f7dea592e56c60de0d1d1d0ad640ae8894cae91653]) (by decide+kernel)
def stopd6_106:=stops 40 [0x1028dae8a253e83cc146dd5d05e4146cf2090bedb49569f4033d44c041cf6dae89261cf67a1554133a7d04b873d5d4c33788aee80857a03923f0a5aee0b15ec1b69f401663fc13f54bb826d7d0b3a7e247a0bea1743f8004a7e8245f58123fac1e3a1f8594632f2ca8443f1aaa9b82ec6355c8281a5d8005da97c81910fbb]
set_option maxHeartbeats 0 in
theorem stopl6_106:stopL6 stopd6_106:=stopg6 (stoph 42 847 [0x8622eba257665a6cb6d996db32e051d74901a1c8e81645d8cda3a04513f6ca75d]) (by decide+kernel)
def stopd6_107:=stops 40 [0x10bce0468bdce1e613d4410f9db0343d802cc6f8276a9730b3a021bb7cd8209eb1d9866b1192283397943930ad2011e985d622f3811a2fb393aa208cf4296ba82c5790c4a7d00598ef04f552eac0b5f42ce9ea1753e8467af9d00099e86c4be8037b4014658fdd]
set_option maxHeartbeats 0 in
theorem stopl6_107:stopL6 stopd6_107:=stopg6 (stoph 102 851 [0x2775dd74f70c34e3b6c358d2c30358cedb4efbba4b4e3abfcb112e1abe753b2e088765d3b2e09d0d5f4b83a182eba4b86ad830d5b3a218ba9c74355c186206ab9d0c45d97105d8c0d276bb32f9c3]) (by decide+kernel)
def stopd6_108:=stops 40 [0x348c154609a304483ce8634eed05f86b5b1a3e37c08d137a250460055e09e7b4bbb03c1c69f4121851bcc3337dc886760fb05cb390aba117c023b30b9885e702345ee727344119d836d7be09daa5cc2ce808c00095d82e5227b2b593b306cc004f441f392b58f66027af3]
set_option maxHeartbeats 0 in
theorem stopl6_108:stopL6 stopd6_108:=stopg6 (stoph 69 857 [0x265bafeb2eba9d9dda259708a12e93ab5d9d9a11c744746313741d8c97975d1d116223a33a353a059713b3ee2ecbeb8611cf7]) (by decide+kernel)
def stopd6_109:=stops 40 [0x504be8ee615b806f442fb18bba00baa949860db806f42b2217d60e8fe913e80b8cdc166918bba00acb37436a306d0ee00265ad4472621ac8030653d43687b800995ea239221ac7d282a0df4bb852e0043e6ec170f601528b8460080aded21a5035347701681404e176c86744012fa1b219501e7bcf7]
set_option maxHeartbeats 0 in
theorem stopl6_109:stopL6 stopd6_109:=stopg6 (stoph 44 863 [0x1dbaeab125a765c74142d78ae9d970c5cb9ee82ba7250e31ca1bb45f2cb744a059]) (by decide+kernel)
def stopd6_110:=stops 40 [0x5e8008c7e12df20fb054884fa110019150fc13ad782a47786e5132f61182751f86e5126f058a3b0dcb10e20997b08413a8fc372096f60f8fe09d4078a443f1ab8275807882a6e1f086f04ea1bb6059843e173009d4370abb0872dcf930c8719841c93d5b46087c2e1ff22c52084c46f8c20101a4da31a3e04be240d15bb6e4fd,0x3ed]
set_option maxHeartbeats 0 in
theorem stopl6_110:stopL6 stopd6_110:=stopg6 (stoph 48 866 [0x1af5bb56ed5a57316abde16f10ed58144b2ea755936f969f8c740289645b7ea5d1d]) (by decide+kernel)
def stopd6_111:=stops 40 [0x10902125f8d648d8c423e37885d8d650da128c2d53d6c2010a7d3a003728849fc44ec402751ea1d4223002751f92cc7bb611f0f8f50e601010bf12f8aad776158fed13f9c09d46ed84c28ee1b91abb2f12f82751f86e46ae8deb18173054b2f614a309c223f585be1302120a965ec2527f498619bc46483760015220fbd]
set_option maxHeartbeats 0 in
theorem stopl6_111:stopL6 stopd6_111:=stopg6 (stoph 57 871 [0x14e4996304be126b9941939e5c77ef028249ae3941dbb082eb1debf61ac0a259090]) (by decide+kernel)
def stopd6_112:=stops 40 [0xc26f113b109ee04685f8456721b9864f1192195beb4432f07d8065a616788b588443ba6d002f765f811a2df3967058ad60db3bc15e8774fb185668ce615b892c42bd0064747e0db4fa00129f125a44fad813adbee5dc1e21b947e6137585f87fd0d9602d4f86178446e00adabf]
set_option maxHeartbeats 0 in
theorem stopl6_112:stopL6 stopd6_112:=stopg6 (stoph 60 875 [0x7453bae9c749710971d8c7441d11d175d1d108e3a3b62fbddfbe31d47b963b88b4967b3ef9]) (by decide+kernel)
def stopd6_113:=stops 40 [0x1bd09d885f58723f844004a74fd86e1ecc33790aec037a20827e1074fa87947e33328976004191cf8f622484edef4417e1ff07da3d1064747d0064b047c1f68095520324a37284a0aac12a8324a772b78255bab0d5186688694618914431a0a0e843b4c841e7051a7711ca447e0b14ec1b6411548bf]
set_option maxHeartbeats 0 in
theorem stopl6_113:stopL6 stopd6_113:=stopg6 (stoph 36 877 [0x765a71d11db63a5fd71d107537e4bbbc2bbd292dd8146444]) (by decide+kernel)
def stopd6_114:=stops 40 [0x20f1aaf40037d1f98059a1b8467a09951421eb7525697d2823e1f1e80326a7ec430fe0079250f8ee123405aa0017e2af049bf917d0bb9456e013f2868d45776209fd87e1f89cc4601a2cdd87a4fe433b10c07dabd00118fc85ec427db4081a27cce110027e08a168de14b56e010f650f9db0ec37da28a1866f20004ecfbb]
set_option maxHeartbeats 0 in
theorem stopl6_114:stopL6 stopd6_114:=stopg6 (stoph 39 878 [0x2b96ca9f702fbdd521bd6df78626d77df3aaebbf7fbddeefdf2fdf2edfbc7db7ef972dd9]) (by decide+kernel)
def stopd6_115:=stops 40 [0xa97d8c098f944417e87e816023e2f43e83dd0fda29f41098be31654f400951f33c64ee80031bc604d5c72a5dd05a07b9f1b8f35a27ec470c450fe0856a10f8bc75a911f5605dd8dc5aea9c00d558310941e5a9b943dc05db9590adc18d94733375aa413a54eca1ec05daaf0042b53784a7a08571d04cb45087ab6a00412b4fbd,0x95eb7b1257b24]
set_option maxHeartbeats 0 in
theorem stopl6_115:stopL6 stopd6_115:=stopg6 (stoph 44 160 [0xc8f2f61bce0378c1bbe0de37b0377c3a1bb60dd706ebbd8efb08e060c260f7cb961ba60dcb06e9ad86e78372c0ffe0dbb4facb81a980e8daf3ef]) (by decide+kernel)
def stopd6_116:=stops 40 [0x3de9ae484053f47ef3f19189e4fcc9ec1beb44b740b111f17a20c223f7dd7dfe49f6304610342c7c3e397089fb1347f164f043f8c594f822c72e8fdf5e327740018de3166ae3974ee8382a3e3744084420064a3f43fabefbbc95f0abaf7c8bec60410f87d00695379444227ec4b1fc72a113f7fa4957f]
set_option maxHeartbeats 0 in
theorem stopl6_116:stopL6 stopd6_116:=stopg6 (stoph 99 890 [0x1d2284ba6eddadea92f4eb5d22ba92a5face24dafc974915aa8d32e954a9ba05b2ba4593dba9c93da735bbec54577596e45d972efb82faeba242ea15ca81b54f6cbb2ecbcd028a51dab53dc91508165d]) (by decide+kernel)
def stopd6_117:=stops 40 [0x2ae4608729cfa20cad3d2b9a15c5013282b74629a1b3d7d30ba855d08729e4656af630265baf4e49f95cc7f307bf25ecc8615747941c81327c7530c5c2aea6e37263a4af47e62333779182aecedb7208af5e7e321bbd1fa0dcb0f8dc22001fda1fce0b4843e37005db4fd8a23ff2f8bd]
set_option maxHeartbeats 0 in
theorem stopl6_117:stopL6 stopd6_117:=stopg6 (stoph 106 905 [0x560b9718e3a9d974c854b54748d474bd5d975626baa5765c0ac55b525c4a4575463b2eea625974a95aeeb174638ea158e923b18ac4a9d8c1159141d293a8e99654d531d01283a4eae861ace2ed12a6e8c71d]) (by decide+kernel)
def stopd6_118:=stops 40 [0x5a06fb672a39df5110e9b41be51342214b780a8cbc44e80df1de1f7147b2f3a4a6f04b87ddb39846e88232f058ad60db5bd52ce09b4123a6f08c000997bab40973d4489bc44e113f2a48ff515277089fda06faee5471fed1ef5110e9f41144d6f4428fe0b13ec4e20db5f58b618b218ae3f89c522fac557f]
set_option maxHeartbeats 0 in
theorem stopl6_118:stopL6 stopd6_118:=stopg6 (stoph 56 813 [0x5f2037d862bf79ec399c8398c2bc5ed8c1a2b82b92c397ce86df90b370c15bb20b49616ff7ec397c1cb60396c5be426fbae9a0c97ab]) (by decide+kernel)
def stopd6_119:=stops 40 [0x99de44b49ec11276c104c521f1e772c06a9f1baa446a3bac35e081aab9d514553b825bf719453b82445a5f1a3a45f58da3f92c4221f9804c00b570f9bb1ac7f088005f69fb1a43fa260262224229f059852d7763387f0598453e0df05aa3f059da5dd8ca18c63f9844e22708cbd8c2b5952518be8c5d2de11802a037cfaf]
set_option maxHeartbeats 0 in
theorem stopl6_119:stopL6 stopd6_119:=stopg6 (stoph 63 918 [0x51eda35a3ef1ef50494f5029ef15e6a9efde2bf79ea7bd151df681039ac31c419b889708b474399d91b43056ed50d3de9a9ec39adef9]) (by decide+kernel)
def stopd6_120:=stops 40 [0x911e9bc9aa86535f467281f35dc52abdf04045a7e0a1454bb826d3e8254d9c74282fd4fc6d683535f4416bd930d227d21085050fc36ab9c1026d21f368bc428e9dd906950098de9bc67281f35dc52a9ec12a6ce3a1417e97ec84169ec6c60f743f040890419f2787742868ee11800133b0a0a03dcbd822418e9b60826210fbb,0]
set_option maxHeartbeats 0 in
theorem stopl6_120:stopL6 stopd6_120:=stopg6 (stoph 33 265 [0x830dbd7662a0f4e06337aec4cd79db107fafdc4df9db0c31044b021f83d6085e119]) (by decide+kernel)
def stopd6_121:=stops 40 [0x1d61014ed048950469f2e8d6d22fac7d0fe9010acf45e686f1088fc79e5f6930c33788c90aed20867a29117e00231fa48617788bd885f429e93977083afac7b463c9ee918ee9ecbd64d7410851268146a083d3f106a06d57735da44f659f177a77005f8bc51229dd8ea8c734fd8e281a54de0848e90fed]
set_option maxHeartbeats 0 in
theorem stopl6_121:stopL6 stopd6_121:=stopg6 (stoph 19 923 [0x112b74d93da1252380591aa5a0591]) (by decide+kernel)
def stopd6_122:=stops 40 [0xbfa7708c0020b60230019554ec230033d267add041cf5da1b3133a7d44e87951ecc33790aec037a2102729f4230007959d8cb414e9ed13614147e11144ca7b09ca7d08c001110659f3b7019680865a9ed12e0f743f088832d56c102341d67c9e111280a3d8460004cf428280f74fa3235ba089becda111065b3c820468404fdd,0x50c6a681]
set_option maxHeartbeats 0 in
theorem stopl6_122:stopL6 stopd6_122:=stopg6 (stoph 28 927 [0x15135d293686b8b4908e0144a21c0a254c0a1c10f5871191]) (by decide+kernel)
def stopd6_123:=stops 40 [0x2716667045b5eb0b7fc61a04a8f99f206950099069bc86e7de409ca7d31583dd0fec0345a7b2050dce090fc2300051d9b8dfd06d7913b90d49fd261866f119219d88603ec033d907dda109f400d4d1f82450a034a3bed020e99f33850513e8fc86ebd84e57de02fed2a5ce098fe8fa11802d050cf9bb9686fef7]
set_option maxHeartbeats 0 in
theorem stopl6_123:stopL6 stopd6_123:=stopg6 (stoph 27 931 [0x10ed9219bef191215a1af8555fafb12fb2292d1c5b51028953]) (by decide+kernel)
def stopd6_124:=stops 40 [0xb03f2c78b1e7dc81615bf7024775814162fdc0817e7cce1a51de10f5808f97b810f28ba0c5a40f7329a0a2e8fc21ec7d63459e084ba97c21ed10fc23021f098bc672a08adc3e626b66714ab086e6ec233d0e1add042335da1391cda3e87cdb384e4b336850580bf6043d80f76195d82c952a10ca73826858fcf]
set_option maxHeartbeats 0 in
theorem stopl6_124:stopL6 stopd6_124:=stopg6 (stoph 42 934 [0x43b78d43abcedde6c3cd90eab3fad77ef3de1d56074afa51ba8b43a9dee433403a8def02cb219a5b0ea30f3b62c6a1db9]) (by decide+kernel)
def stopd6_125:=stops 40 [0x148a800e6d4f6108617ac08d1e001cac3f494115b98135b33c4648376f9d08cf410ab74108cdb68a447e8808c7d14e97c29ea086de7021659f33b21d190a88a14452a228c834a88f4229481228d37984dc402fd1eee588ee615b8210cf434a0bf41964126f26aa145c17e87e11800cb010504faf]
set_option maxHeartbeats 0 in
theorem stopl6_125:stopL6 stopd6_125:=stopg6 (stoph 46 940 [0xa79baeb67ddea6c54d90299630bfa6a99b422d7c85f3282614735d07411ae0504a1dea32259]) (by decide+kernel)
def stopd6_126:=stops 40 [0x18bb2f330b0cbececcbacf450ec28cb2f32db09c2cdc552118072a9602158061b2f0ddb0392cef704667644b0b4aa008a96024f0925e11b04e4e0df6123e931b846c132f24785f80135b40a13139895843500a6f095798a4a3706bc468d82ec139591f552022ec760bb04abc011f50fe44453b84c5a08539d0008408cd3ad]
set_option maxHeartbeats 0 in
theorem stopl6_126:stopL6 stopd6_126:=stopg6 (stoph 69 288 [0xf6ebaac437418ac0e564f0e7b0bf8763843bbc077383bac1b7ef781dd60ee7074b80d2f06959d742c7c151e0723031180cff0eba1dce0dbf25fd7f0edf077183b7c076d97f0e8b076b827fc2fee858d82a1c81c7c1da6af0ed31acd03b3c1d769d7]) (by decide+kernel)
def stopd6_127:=stops 40 [0xf6e19141e8a14745f832465ec74191064b371e8844032416a864784405dd01ca40c9042a0eee8fc14a0c3087c5e0c9197a34191064aee3d10fe0e5123b3d28e8447e0e5123afa51d0c8d07f68d1eb03f2e3e2c74fb9816165e1f966e66ec8b622ad836908c2cc0c146c230b016ac0abc228b0105dcfaf]
set_option maxHeartbeats 0 in
theorem stopl6_127:stopL6 stopd6_127:=stopg6 (stoph 63 822 [0x961dfe2db6a7c765877b8961df63d89ff7efb6da7b8c7527c0ef70f3b601dee97ac1da7d3e1ecd61de600b6db5696b56d0eaf076383bccb536db68b5b4f61bc69]) (by decide+kernel)
def stopd6_128:=stops 40 [0x2180fb00cf642f6207eaa68d5f716477c8c166b0432c164f066e2cd4ee08b6dd62770459a60cc7c15baa1aea3b9836e01bd0c18847d08de8394bed261856e09b10cf47a22fc00463f490c2ee217d0a7a4e5dc1869bf837a2cd4fa08b6f487e5f4142fa826c6ba9f515a5f832465eb7]
set_option maxHeartbeats 0 in
theorem stopl6_128:stopL6 stopd6_128:=stopg6 (stoph 30 960 [0x46efbcdd7de3a50b5d2fcfbc3b7ebbecfb175382227c4fcb]) (by decide+kernel)
def stopd6_129:=stops 40 [0x88b9883d4142d1115e1dc142d1aba2bcb23b8b355c06baadc1422cd4efc06ba87eb15043e07c28d8322cde23243337da8866e0fb56a00231788921737f5109dcd0466ed1020ebbb265192eb9bf38d453b8b25403233764aa750021966ec93254c914e619127e619bc800a8fbb]
set_option maxHeartbeats 0 in
theorem stopl6_129:stopL6 stopd6_129:=stopg6 (stoph 137 188 [0x475d1d741d11107180c7e0f7cb4ecb08e0593813e0c76f787bdd960187bcb629c43a5bfbc10e81646117c3c5dce1e26f797c18ddcfec3c3def4e21d39fdfef576f1b605f1d39c3c2defe70f033bf7874d87df3f76e585bc765bb18ac1632e79db3d8db1765bbef52dd]) (by decide+kernel)
def stopd6_130:=stops 40 [0x5247b7309fc42064c847600a3a8fdef4417e0c907da1e80072a8f8463a0856ba12d2cdb47a23f440463e25d2caf9b043bce2c10f9bb44994efc1af096964deeb72c6184de2276213d9c4dccdc186abc11738b1f1b9994b810fd008b166a3f2ba93788c90ccdf6a219b83ec00284fb5]
set_option maxHeartbeats 0 in
theorem stopl6_130:stopL6 stopd6_130:=stopg6 (stoph 88 966 [0x13f2c96207527dd0e46da60c897d3d7242414ede17c4a9c4d4a46ed96050975d02ee2d52b14f7ed6d3f5f7182b5cf7814fd77169ec911d25c425c7631d1]) (by decide+kernel)
def stopd6_131:=stops 40 [0xbc376c0e4a2087c761774072b443f581f963adcb173a20b0a0cb2b11bf72256758cac1ca119dac5ac1ca81f52058b28d08b1333a3d836c10acf44ba8ca1088fc79e7e836c18e8f7b8b33764fa3f0619665ec9d464d84402d502ee80e5215682150fc3226186e08571d096966ad103d163d0969665e8ad47e32f6064419200fb7,0x186c]
set_option maxHeartbeats 0 in
theorem stopl6_131:stopL6 stopd6_131:=stopg6 (stoph 81 970 [0x158ab0fddee4df795ad77b9355fbc3f107af9587af841fab055807ad843e2b9ed08c525dbef8cf61eae2fc6087ab879db765c1440f532967776c179f776cc144fa0c3d2c1e7e94f9ee587a783d1c1e769]) (by decide+kernel)
def stopd6_132:=stops 40 [0x1966b9bfa8b9519628caf5dd95ab3b2ad19527bbface459a04c239141c95194f393b8984227eff45ca3f91d4223f2e6841d7b65283fac0fcb8f8b1d3ee5220b0b065958a146c230b016ac0abc230b02eec0c5d979985865f67665d67a2876146597996d84e166e2a908c0394cb110214faf]
set_option maxHeartbeats 0 in
theorem stopl6_132:stopL6 stopd6_132:=stopg6 (stoph 56 983 [0x7bccbfb9eebdf599ee8e82b775ba12840b32f053410ff7d6c942ddf1beff7ab57be355ab0c43235618cab0]) (by decide+kernel)
def stopd6_133:=stops 40 [0x825cf5ed9861fc132a10137f87c7a8bd088ec24ecc14fbd05228fc24e78747bdc6821f1ba2ed623f0fca6e5dca36d137993c55681be921d3b8c5d6f65fa32f57b65db44fa60345ca7b143a14656f65ca1b5da277300a2dd3dec12ea3f061ade5cd43c2b447b5869c119b8aaccd29dc936b3b2dc7bce08cdd16a2614ef3996af3,0x3fd24e8fe5dd088fc4]
set_option maxHeartbeats 0 in
theorem stopl6_133:stopL6 stopd6_133:=stopg6 (stoph 51 988 [0x25d9790118e0820bbef6b5e11aebb02ca7755817dd5fbfbbaaf367886cfe3ee051bf76259755896559add]) (by decide+kernel)
def stopd6_134:=stops 40 [0x1198467a66f5f51aa88d34f211816f04cb3d112a0e050cda9f456e119ea345119ebe99ad3689f4233d466a232d7d7ed170a120d7d240a23253a84dc233d250a0fdd118ebeac1080968447e509462a0a0a8c34eeccb46649f78198e9f51826074f6cc52c06d94ee60545fa7bd82f347e5cf2c078b4f64b308bf]
set_option maxHeartbeats 0 in
theorem stopl6_134:stopL6 stopd6_134:=stopg6 (stoph 57 993 [0x1ad55dd08e578e9c8b42f8472be31d4e2f7d718f6e7cf733fee9c4b9a578e9ae51c02cc6e817ddd585b33f8fba19]) (by decide+kernel)
def stopd6_135:=stops 40 [0x3c58dbee40b08bf01b821f1ba36d11b28cd34668a333c8422ccd41434800e8d0fd60465e1774072c247ee963050a119bbeb8ded771bcacefea38341129ee6162050a8fd62a237627f088fdd2c08cf5fb4186be86ed03929e425a119e858d0ce288d710fd]
set_option maxHeartbeats 0 in
theorem stopl6_135:stopL6 stopd6_135:=stopg6 (stoph 97 996 [0x43a3ea90d36586fbcf7f1cd2292cf7b8aab32c8bd8bbaadd5bc6b5d4af756fb7417b8b3dd2d60bdc5ab074757b8c57ee3ca889c6a6b1b44aabdb5498ce41a720d08e4fe0bdce55b575ced66bc98c]) (by decide+kernel)
def stopd6_136:=stops 40 [0x3b000e48214fc7212d84c5a163619c588d767af9d337b3d46aa80234d8e610265811280603e209960702c336b19aec468b119ecf4cd6cb59aaa008cd6210d2d8465b3d7d68b859ebe74906cf4902a008c96358413750942c1fbb118ecf4186cbc376219d99c51f99ac4317b76e08b2e01607e4fb7]
set_option maxHeartbeats 0 in
theorem stopl6_136:stopL6 stopd6_136:=stopg6 (stoph 93 1002 [0x482b06b32faf6e9cfe055724e7e6db3ef18ae2e9ae15f18e81538ed7c83b32ee8ecfe84a08a7df5c659b9f9f7e7cfaba58df7af4b1befecb55d2d6fb9bcb42be31d02c6487bfdbb2c8b3ef]) (by decide+kernel)
def stopd6_137:=stops 40 [0x33858cdf636cdd656cdb88c7227f09bb03f788ced1be87e1197022ee140dc167b5582ec38ae5211960b3d5dbb480e2b5c82ec636c56f9b46eabb9046163908cb022ec281b059eabc1761c565a2cf4fde02ec38aa1075400bcac42615dc10ac7afad7af4186e095c10ae5acd957afb96ef4006ec402153b9]
set_option maxHeartbeats 0 in
theorem stopl6_137:stopL6 stopd6_137:=stopg6 (stoph 150 1013 [0x1ee08e88e88730754a6a145fea554b2e898adc9954768829261156be7fa068adca104cae7f5f3e248364821b6c4ec8165c24239aea80d428bfdfaa9654bb36e41fc68a6276d1087edbcb375f3e29334146ae7f5f3faf1ea2510ae5116b8914cbcf6e4f4ad9e91a2121154a4f44d22a9499ff9d3f7]) (by decide+kernel)
def stopd6_138:=stops 40 [0x1fda802385805ab37142c24a730ce748002d54842816377cb8ded5bbe9c00de5427798847c08820b56377cba38d5bbed4c0e0d405ab23304d6a0028560c4250502c2208265411280603e209950702a3066d607960b560c33955b80470a3f7a73011b46e0070687a6290264f86e2a960e2d88df6767fd572019c710fbb]
set_option maxHeartbeats 0 in
theorem stopl6_138:stopL6 stopd6_138:=stopg6 (stoph 112 1036 [0x4aa59ef524b254ae87bcbc6212aa4df7ef1a2a4d74665d526fbf76d12fb86418d4d0605076456ec7cd2bc9afea9a01640b192e7b95e3aec83a844947031288973db476454eae93ad8c0c2e56873766bd399f1]) (by decide+kernel)
def stopd6_139:=stops 40 [0x3ddc08566ecf35887e1635030c4b6cbd1b2111f874504c25dc593b99b982cf7586094fa1612dc19b409547bac0b2b2f46d8442c108a1fee066843e3708eb3c51f772c087c6ecef43d06fb411b1fcd23f00b316bb13b3b6930b82ccdbbe9c6aacdc1be60011b1fc9f0bc1660b55055ec675b19d2cdc2aec21c9b37da9801c8fb7,0x50e117087c2fdcadc1ca1616]
set_option maxHeartbeats 0 in
theorem stopl6_139:stopL6 stopd6_139:=stopg6 (stoph 97 1048 [0x2b9f0daae4f79fad775c924d24dab58814f60949f01b3199f1c2fbf0554e155d0c703a11bef2584b92c44b10e9d9b632cbefe95c2a915d3a097df2c15bae52f1b2e202fda2f7748b692e60b5d9]) (by decide+kernel)
def stopd6_140:=stops 21 [0x3e6cdc52aaed604e58f5a301ee1f9603a2c130b1a2b703dd8305ab75860963d0b0ab7066d412a8463702d59b9bd5621f8abc225b9605dcf86e22750c5c1bec0a1c23210faf]
set_option maxHeartbeats 0 in
theorem stopl6_140:stopL6 stopd6_140:=stopg6 (stoph 37 813 [0x6ac423c210e743108f078fad26866d8f787b19588458743bcd6937dfef96ac421c95887158420d5d34420d5d34393dab]) (by decide+kernel)
def stop_d_6:=(((((((stopd6_0++stopd6_1)++(stopd6_2++stopd6_3))++((stopd6_4++stopd6_5)++(stopd6_6++stopd6_7)))++(((stopd6_8++stopd6_9)++(stopd6_10++stopd6_11))++((stopd6_12++stopd6_13)++(stopd6_14++(stopd6_15++stopd6_16)))))++((((stopd6_17++stopd6_18)++(stopd6_19++stopd6_20))++((stopd6_21++stopd6_22)++(stopd6_23++(stopd6_24++stopd6_25))))++(((stopd6_26++stopd6_27)++(stopd6_28++stopd6_29))++((stopd6_30++stopd6_31)++(stopd6_32++(stopd6_33++stopd6_34))))))++(((((stopd6_35++stopd6_36)++(stopd6_37++stopd6_38))++((stopd6_39++stopd6_40)++(stopd6_41++stopd6_42)))++(((stopd6_43++stopd6_44)++(stopd6_45++stopd6_46))++((stopd6_47++stopd6_48)++(stopd6_49++(stopd6_50++stopd6_51)))))++((((stopd6_52++stopd6_53)++(stopd6_54++stopd6_55))++((stopd6_56++stopd6_57)++(stopd6_58++(stopd6_59++stopd6_60))))++(((stopd6_61++stopd6_62)++(stopd6_63++stopd6_64))++((stopd6_65++stopd6_66)++(stopd6_67++(stopd6_68++stopd6_69)))))))++((((((stopd6_70++stopd6_71)++(stopd6_72++stopd6_73))++((stopd6_74++stopd6_75)++(stopd6_76++stopd6_77)))++(((stopd6_78++stopd6_79)++(stopd6_80++stopd6_81))++((stopd6_82++stopd6_83)++(stopd6_84++(stopd6_85++stopd6_86)))))++((((stopd6_87++stopd6_88)++(stopd6_89++stopd6_90))++((stopd6_91++stopd6_92)++(stopd6_93++(stopd6_94++stopd6_95))))++(((stopd6_96++stopd6_97)++(stopd6_98++stopd6_99))++((stopd6_100++stopd6_101)++(stopd6_102++(stopd6_103++stopd6_104))))))++(((((stopd6_105++stopd6_106)++(stopd6_107++stopd6_108))++((stopd6_109++stopd6_110)++(stopd6_111++(stopd6_112++stopd6_113))))++(((stopd6_114++stopd6_115)++(stopd6_116++stopd6_117))++((stopd6_118++stopd6_119)++(stopd6_120++(stopd6_121++stopd6_122)))))++((((stopd6_123++stopd6_124)++(stopd6_125++stopd6_126))++((stopd6_127++stopd6_128)++(stopd6_129++(stopd6_130++stopd6_131))))++(((stopd6_132++stopd6_133)++(stopd6_134++stopd6_135))++((stopd6_136++stopd6_137)++(stopd6_138++(stopd6_139++stopd6_140))))))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA (LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 stopl6_3)) (LA (LA stopl6_4 stopl6_5) (LA stopl6_6 stopl6_7))) (LA (LA (LA stopl6_8 stopl6_9) (LA stopl6_10 stopl6_11)) (LA (LA stopl6_12 stopl6_13) (LA stopl6_14 (LA stopl6_15 stopl6_16))))) (LA (LA (LA (LA stopl6_17 stopl6_18) (LA stopl6_19 stopl6_20)) (LA (LA stopl6_21 stopl6_22) (LA stopl6_23 (LA stopl6_24 stopl6_25)))) (LA (LA (LA stopl6_26 stopl6_27) (LA stopl6_28 stopl6_29)) (LA (LA stopl6_30 stopl6_31) (LA stopl6_32 (LA stopl6_33 stopl6_34)))))) (LA (LA (LA (LA (LA stopl6_35 stopl6_36) (LA stopl6_37 stopl6_38)) (LA (LA stopl6_39 stopl6_40) (LA stopl6_41 stopl6_42))) (LA (LA (LA stopl6_43 stopl6_44) (LA stopl6_45 stopl6_46)) (LA (LA stopl6_47 stopl6_48) (LA stopl6_49 (LA stopl6_50 stopl6_51))))) (LA (LA (LA (LA stopl6_52 stopl6_53) (LA stopl6_54 stopl6_55)) (LA (LA stopl6_56 stopl6_57) (LA stopl6_58 (LA stopl6_59 stopl6_60)))) (LA (LA (LA stopl6_61 stopl6_62) (LA stopl6_63 stopl6_64)) (LA (LA stopl6_65 stopl6_66) (LA stopl6_67 (LA stopl6_68 stopl6_69))))))) (LA (LA (LA (LA (LA (LA stopl6_70 stopl6_71) (LA stopl6_72 stopl6_73)) (LA (LA stopl6_74 stopl6_75) (LA stopl6_76 stopl6_77))) (LA (LA (LA stopl6_78 stopl6_79) (LA stopl6_80 stopl6_81)) (LA (LA stopl6_82 stopl6_83) (LA stopl6_84 (LA stopl6_85 stopl6_86))))) (LA (LA (LA (LA stopl6_87 stopl6_88) (LA stopl6_89 stopl6_90)) (LA (LA stopl6_91 stopl6_92) (LA stopl6_93 (LA stopl6_94 stopl6_95)))) (LA (LA (LA stopl6_96 stopl6_97) (LA stopl6_98 stopl6_99)) (LA (LA stopl6_100 stopl6_101) (LA stopl6_102 (LA stopl6_103 stopl6_104)))))) (LA (LA (LA (LA (LA stopl6_105 stopl6_106) (LA stopl6_107 stopl6_108)) (LA (LA stopl6_109 stopl6_110) (LA stopl6_111 (LA stopl6_112 stopl6_113)))) (LA (LA (LA stopl6_114 stopl6_115) (LA stopl6_116 stopl6_117)) (LA (LA stopl6_118 stopl6_119) (LA stopl6_120 (LA stopl6_121 stopl6_122))))) (LA (LA (LA (LA stopl6_123 stopl6_124) (LA stopl6_125 stopl6_126)) (LA (LA stopl6_127 stopl6_128) (LA stopl6_129 (LA stopl6_130 stopl6_131)))) (LA (LA (LA stopl6_132 stopl6_133) (LA stopl6_134 stopl6_135)) (LA (LA stopl6_136 stopl6_137) (LA stopl6_138 (LA stopl6_139 stopl6_140))))))))
def stop_x_6:=toC256 stop_d_6
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 147 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nx:=stop_x_6) hs stop_cfg stop_l_6 rfl h
def stopd7_0:=stops 40 [0xdeef31fd669bda263fac11260235016e5ec033b04befc14787ce6013f046734250837c81a472afecfd1fb3ec33e47f088f7e010d202109a1bdc33dc7f088f7e010d2fe891fbc105c507fa19ea7f4c3e804fc12fe5070af7]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 316 150 [0x90519208259421478ca568103319efa08221607f503b1b7110bea2493649105bb30c875135c84727f0f581599cede7fb7010ef6a1211c176e9c41f96e0831448e6a935e44191068515ad48239ce7cd7199f0c4ff9e3c8f47a199463c0bedb874fe44518220c04038c76092a4653f4e2168e38267d0ba3580c64849c7053829c1,0xf2a6b1311d5423931e4a8c5638a8479ad210e30471539c787d38ac7860718f028212816b0111470dc0304c239ccd78c5cc38095abce16e11412fa65]) (by decide+kernel)
def stopd7_1:=stops 40 [0x619fc4577e042bd0013747f097f30bb885f702345fe727708c00899c13f54bb859c8118019f832fc37b2b290233aa7f078a0033f0431b7d84fe00f33ff49fcf0266f00cec1024580d740bda7b08c7dd8061a6025cc075a06053d8460025e0fbb]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 271 177 [0x8ab970a6b85f33504f54457c668ae8ae942383a2bc58c134542382c0538231c416e21891a0560b1108d150588c70538bfa707cb6e730e071415b72d564cf578e0c608a704028470642382266a87396e2501029142392094190923edd3825234398cb798cd7135922b5dbdb9cc3db9ac107f196e31c1285a3fac92129cd710621,0x84ea7304f5cb5756bac620d7110321884ab6c83955949542f866ba6a9c3b54d51d2bf5fdf4d446bad35104910c5382969aac705c66]) (by decide+kernel)
def stopd7_2:=stops 40 [0x7e30d093fb41c3fbc41953484010d050188797f048a124787d8654727d088f7e017fbc8fde697f448fde090a20c2099b40d0df60afa1a2519fe1334c9f4027e087fe8d010cff1fc7fe513b85953fc2604259fd261801e0fb7]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 338 160 [0xed2f74e27e07c57ba7e7a062e032b414440c7dedb0e019384fe335cb1358191bdccf818f85182235c68053345b43ac36206361d818b91e806264e216b05cfac4fc0c3cb3e21d60b89c739e5c040c2c0a7680423883629c118e0818380bdd18211c104a6d5238193aa4eb40c1c0181802db00167840bfc3a27c02934dac6298d5,0x1c584070e00e0c01b1840dfc8167e81bd80dbc1ac0fe890ec400dec206be74d606ee011040dcc206ded60821b5440dac06ce03630cd37f37510060b884700d6d18211c035f460606b610beac5113dc0d5c06a6040d3c0818d8d7034b19f7289ee01a38480d0dce067e33e213f00cedee019b8639ee061ef700ccc8e7032f19f4,0x133473a5aedd0ecb60fb18901b380e3c2140]) (by decide+kernel)
def stopd7_3:=stops 40 [0x32d1b02ddbda674de4e06491ec033b04deca3c6e61bd4092a7b08c00cf4136d048b1731e566f22632fa019e966026fa51831baae6125f2e9e0e3ee26ff1fc712013f3f282221c4824fe111efc025e434889012144188782faff]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 355 228 [0xcf924847a6a4f16820a6682e2c4924378c8f1301684a6562b968a4b9733e3bf9e5e335a14828acaa53fd617ca52ca2920b0df21208ea4b9405ca710b52a25a09b686b90908e499501c60b0dca37193b54c440811452e8402b1c9f744fbefee21f643de5cb6d00a4de396f224a8c19e7b6483273db26da01b6a3066dc96c6da01,0x5be5b59e2e30b168c8484c61ba0cca6ad6258c113f98c448b048f030288ae11c3791052f252f528e0d164bd6304370148c54106e209368894799aa4704028a508e71aa269bae2250629050d728a1cabcf9f4c12a9658a1e320a1c2bce9fa]) (by decide+kernel)
def stopd7_4:=stops 40 [0x1b0415d0c3efad0d0fe00f33ff49fc12ef3c51bbb074bdb42c3f8067689808122c06ba05ed3d8463eec032f30d31130130a30630f2e603ad0302e903e35c8f6118fbb00deef31fd669bda263fac130a3062890a6d808d74fb]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 307 246 [0xa83af9573c4122d6cd7ce6fa82c1119f6e282386e5bac72d82c5043b4a3836f9ee090e0483008fe40896047b19f98cd71d13dc11dc008e6046f02089f9ea8ae0235bdc046746021f83f59715fdc118c67c117c2051b8b035ee9c4fc57ba7e088e045b481c0c4044f09f822b83809ac33c073f5822981f70113de2b20873ce151,0xc08a606355186f3d679ace382025f84cf88097e012ec0227e21ac463881651c128e240909f88267d73a73de3ce73dc108c096e0e704b37ba8c04b32970041f208f688095e4479ee7eb6c041b208468882558129d18094604174db84cb44127c09365ce4cb76d4ddb4092e376c124c74adb8ffd501b600826048f2e7251b6f5f9,0x99604c702618122]) (by decide+kernel)
def stopd7_5:=stops 40 [0x272ee2c53edd041d7d68b87f08c00899f852d7f058ba5eda2a3ff04fdfdd52fe1835ec136e97d6898fe1674fc3a6bf8f4dd2f6d110fe11800133fb49fc1032d7db674917e822bea3457b048fe00a33f068ba43808fe0f14fc152bf85d5d2f6d0f0fe019fa260218dbec13ac8ff]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 336 307 [0x82da396e26b4e0820585b8db0411d627e20bea05014e30a8957f0146b014f5b6c6a850fce6cb53b295aa3aacacaad3aefaf6a82e439b194159d750287f55dd5b648f9a8ce33043ac451c0ed6a3181c41b54238290b0108e37aa8c44829c197058201040b01116d02e3041105b402dea0250459145c54ca20e6b3eb5aa03ac241,0x56a84551653adaacb9baa28f08e09ee5aa8eb6ebbea579c705192da95f404cf80a5ac04b7d19e318ac113f358e881f13f46e02c5182235c68538967c9768e5b88242da396e39e9cd72c12165b88242cb67a271cb66b0108e4b]) (by decide+kernel)
def stopd7_6:=stops 40 [0x6909fda3e1f9154d234747f404554ee110027f790d2225bcb2fefde090e22e424185438282c18fe013f047f8f7ca2770b2afe44374bdb46c3fc2604259fd261866f115dba10cf4b02011fc25fcc2ef10fb74217d2c08605fc77ae97b68c83a68ff]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 363 205 [0x7fed65c03b327fdc0d4cbb54467da392e25eb413cc0946047b0075e2f82778034b25af9f972bd7ca82f74e21cb508e6b809de467c97104cf808471024f804770b25c03ab27c03470a3d4473dc0633dc126c08de03c70074e2f92ccd70595ebdd53831832e6ba0539ce67fdc11ac89402088f08e0a8f07dc119c074603874a8c1,0x6f1d67050b1dea0827d9d0105cfbd4970146c6e028b9d2de0a264e3a179bba8cf2f04143c0a163ff83b2cbc50f3ffeecb2f4284141c6ee896c4140c0827f8f1533c36277c5413ed6f74dd7399e11c9738e08c705382099f10b688f0441cead827b813cc267c04133e2009560487233e201dba5a0357225dbf827b8129c090646,0x2388f4337f4100a3e04dccff4442102848e66e7da84713e8dc05130287804ff7b]) (by decide+kernel)
def stopd7_7:=stops 40 [0x5e61a6226ce59bbbf9c10c6584c881a9ec83838861c6ee0e74fc10ebf8537b2eed2d0feb862f7ec0eb46958fe217ecbbb4a43f9218bdfb265f5a4e1fc033704bdde1c6e61bd2ec1255dda4a3f8cc4027ed231fcd27e588662093f8447bf00869011fe26578f7]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 257 328 [0x33dd2f92df273c61f6d76df2ed0ba079e71c1b7923a6fce9014ddd04092dd252e299f1f2d01b8cb0dc6333c6388dd0069c0d085381815678c64a0d1c58f101d66c105199e9c420d38a5e305382b1c1106e02b1c14210220d84bab1c9759d1bfa27490741d3da71d08e2b792d26a4463068a19eed46787211c11467cb25822f01,0x1192e92ec65be4767385eeba8cf2f4d04fff1d39cbcca33]) (by decide+kernel)
def stopd7_8:=stops 40 [0xec217d1f28605fc42bd97769c8345fe7765dda6e1fd10467e14b5dc163d97b69a8ffc13f55d9776998fe1672ffb074d7769887f08c00affb645ee08b068d1294127f8c9dd00066e1694ee699b9652004cee118fb700c34c045180d1409df6434bca23b84600ec30fb7]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 301 338 [0xcf055f25e54f0b782ad80ae90a852a0b16cfcbf3dd96ecb058b5bc2385e06e8e79fe80aaecf2f08e02c381109f1006ba31c113ee8837742380b06043713a0e99f189d467a715bc96ce182bf815ec2815ddef110168a581440c15cc67dbc37979f99f2cbd38199f9b8c7015bc21b8082b18157c02a9856f759c156c1f4d974357,0x20ae61294a297dd972bd0fe51c43aef424e67ba02b592c2a0cf4274378c56ff5d74160c0ace62e9546678a4733dd28e5bc4e82b1b8a220cb7dbce38e9ba08e1b89d10f5dbce38e83188e79e9c41c6d074307f9691c370f5b4711e879e82386e2740c5cb42c108e200c]) (by decide+kernel)
def stopd7_9:=stops 40 [0x1031c9f419abf8447bf008697f44b7965fdfbc12fe235055a3419f055a7ed055504a20ab41338fe0975dc20a5f4033f04bbc15629be88d53f0aaa09457f0828e4fa013f047f8e34a2ee70905851fc577d97769d87f30cde23242bbec219e8f94023f307bf688fb]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 417 355 [0x83b50a4815095232d259141fc239251cf6087f138cd7183f8252e3358ca71dcf4e254d24038c932a91dfcd097d32a42c85e21761bc0e4518288a8d8898a3c6405d8c4318e83382222d0c553e4b83fbb188031743e5b2e3188542066b6dd054a20d54be0525c37caf43f827508ce08c57792e120ea20d08e2b7a7dd8c4082ea03,0x5f2ca69a7ed2951435666aa9a6257173745208d722d6267a2cdcffeed9b974a327ff35829bb9ffe2562e942553d1489a5abcfff99abb9426592fb19addce174a46a0accf925dca9772892e94085433d34c94a4533411cd60b9a4ed925da4f58b94976a5347dbac96633fb11e6bb0deb0cff6af249219fedd9766f8ff2aee8054,0x9198c4a5e782d3822a3b65dc985f299afb18928ad27d9bf8]) (by decide+kernel)
def stopd7_10:=stops 40 [0x171100f55776a18fda821fc00f558d3f4fc2b2397d69e8fdf7a39c019abf8447bf008690b2025fde2683dc146297d1448fe0f3051aeed05e50666bd84fcbe8057e0a314df42f2bd84fc727d009f96404209438787f00cfc12ef2018a6fa4ab4386afe5871cfb]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 319 418 [0xe4d7225910a20b5c9438a333c79c4205ae5a9079c3b2cb4d314608859bf3867a913149cc908e3b0d89db4153ac3b7827619e98bb46ccf0cd6202a962b9c398c40611c160cb8cd718b8b462fa291566ca64c63b76bffebf649106c5825428a51caa8340a3160bffe44a2ccd0c964591308e6b11fe5d894b8cd64931880c2382c1,0x48428c972d3eed02119e1efa210208b3700abc363112ca38ee633584707d4e7a1ea04e62eed25a30a210a82b7aeed14d3e7972b934df972b3995e7b2af2eb842a19ae5396512729ae4b2876]) (by decide+kernel)
def stopd7_11:=stops 40 [0x1464063fd4630f37d040b1e3343757def46fbb19ecc60965be8a2d81131cdd680a4fa010d27e59012fe283f6be88941624094c7f0b7804fc7ce3fde4fd12164052a023fc2de293e804fd12164052a020b5a0e3c7f0b58a4fa687aaff]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 348 458 [0x508550c83fa96492fbe54d34d4a5a36525412544d310b257353244ec65ad41ad60a4a23590dc91acfac6a082115d931842a48fe482164aec9f68a2b926964937131d8ae64b2bd1fcf6a41fd2648fea54d34d31cb85631b193a514c9723bd0b65752609b29a72e4772492acb9329ad485f298488ba353b94e218c692ddad62064,0x13252d2f392c904d0fcb65ca69a698987852952b52f50e55d4c7526f3b50732c910f2b4972f1c1253931923298729312e74e714969865eaf2b2484c6072ddf962c95df1341ba48264b2548612c909044ba12c910a21757d07f08549048592a46ea3fa947f1d74]) (by decide+kernel)
def stopd7_12:=stops 40 [0x29abb830472fa58f0fe01733f0868e5f5a8a1fc033f040ad6de1bf4158afe2175dc5da397d2c687f00cfc1126de08d4085afe9872fa2eb0fe019b825eef0e3730dea04953b8066e09bb92d0dcc1a6812f2ee118fbd00cbcc34c44df4b31fba09bedc6201c28ff5]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 398 540 [0x6a4508d73aa84a5a584a38250c120e08d3049f8b5424ec119e10937069d77c240c11960bd5dd79c77c258491823fc118e08bf04578229c113e0933049783089b044b8c55e57a54ac6887088b19659bc16cb7eba5092b0493a58477823ac118608b72bf5372f0248d18123e0246c122e2584898243c121609070481823fc11f69,0x4cbbd484a333e30264c93b439c263c6b8044d8262c94379d6b0e31c40b8130e011296a05808254d18e0a0097304c1825ac12fe35c425edce12de096704b18089704bb838c70425cc04b780258c212d600967044981612c6092b011be8c0e33df10927047b8257c11b60c256c848255c12a6e7049de4b0243c11e6094f0656ae,0x98b6084e98a382c18c14ed05b84e78272c138e09bb04d980309c304db826bc04e79018473583f84e58129719ac271c3b09c30826fc066b08e04dd809b746252cdc108e04d9809af2026ac858189234269c2d7099f02203495a13460384cd85266a41c66b07f049626be76c09a70b09a346225a47102f19ac099f3b099b462034,0x4ef8164b8cd6084ed8638130e08e0b04275c4b865aec51b8ccf040d23684e]) (by decide+kernel)
def stopd7_13:=stops 40 [0xd95f8066e8985980a560280c071aee0b94e60cd6ee118fb700ddef31fce69bba26ce59bbbf9c10c63ab0c0bf8c66440d4a77082b7500cfc10c6df6102fe9fc01e67e1d14f49fcf026dec13d8066e59808102c0cca77007180e71cbf]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 365 629 [0x6b04d30194f5dbacb1cd8c5a0ecbb35a9cf7497632ec5ad1f735aa0a18b1a06e1ace383ee521d179e3a81454daf52f459a97ff048ab474d7183f889719ac0a251114e168a2a6c8287f44bd60c95aa6db4239ac12d7a9c0d5ffe42631018470582c526256c92d3052e4767ff54ab293b52a5c61b88cb861a95b94c18c44b28e0b,0xa2d5dd25f6a6992f9e4772263285d6c5e75941e686a69efaa945bae31d942c6775549cd977365e2eda852a16f8c4498d585f2c7cd4f6565a56c92d2553b54d73c62718e828dda493ac8d5b9aa11c9764acb58c56466d0767b4f254166e462d3ffbbcb5928caffe1ad38b9aef1d72565986ab2f157390afff4d17bbbbc55932a1,0x10f16cb3d9a5a3970b34b678b242a4b935cf64770]) (by decide+kernel)
def stopd7_14:=stops 40 [0x2d087f08c00cfc14ac2cdbf2281050d7bb61c917e82391a342ef42c9902133a3f8066e8985980a5602b8c059aeefcf512327740019b85a53b9a66e594801300cd6ee118fb700c34c2cc045180d1409da7709fb75005180f11cbf]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 341 699 [0xd3259a129a69920d4e1ba9bab964b659b2a6473644fc8e96ac60966308c6c6213e0fe120a5231a1bc923f916d8c77245b4641ffda60fe44b652d72c9d9b2ca28c72de4ecdb11a9910d19719b39b54b95fd45388df4fde1f3ce0d0215b26b275cb93cbac836c91519feb3d4c9152c166e11c40b19685e792d73cd2d8c44b28e3b,0xdac5cfd557951cff5e143bb9d5d7255b58a83d64d92a646ab2adab1eb8ebeea49349769d6d43da9235366a94d5a5a1d382cddaa6b1b40aa577c2f7691375c85f3ee0d50082ccfb55d728659fbac3d9aa79ea5676a5ed2438842258848ea0fec5b28ab26df659963ffbb2ca1fc9a2936d94bdd170a7aa7ab36509a68c7259ef94,0x7b922c62240b00f355164d6289eb73633dceae7af8a966d72a4adbe8b7b78ac3353964cb1312a]) (by decide+kernel)
def stopd7_15:=stops 40 [0x90aec70867af07026581f1008fe12fe6177887d8e10be826430219dd7f10a8e5dce2e0d1073ebfce1cbb8e443f8460044cfc296bb82c57b06d8e5f4b2e1fc230033f4459b7bae0c045b3f050966365438b1f776843285a32c9fc2ce808a0528067e1d31cf7]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 477 763 [0x2d19746341971fc49da276d541acd6c6f396c39606118306c18260c0b0cb1fcf60cb0c231ac303c0a0c1f04537c50e7ab12868bb16b0e58860dbd9156b0c0708182e0cbee5545a979e31899bb10deb0cf0ed8609bd994303dae5860580c076b671975426e0fe252d05869cf618060bff05fd802fddec2feca450ce2d4b8fcf0,0x2a9e2d4018868cd69da73583f8061f8ad69471d83fa70ae6a030edea733f1d456b68ac0c2f5bc32545b1a186e0c3306158309c0186e552b442bda2b48da919e18662355213756248d0586185e0c2b15ac7a8b46e088b5256bb00c27122acfd8954ad0599f2cf6085ffa4d65a4cd0300c183e0c170293b47632ce3fbcac9ae4a9,0xff55365d1f688863185656d78b9ba215ee9ea72d1080c5f062d87550315c5eaa70a86818a61fd654f068fe9cd7183fa70a96a10d08e3b07f8c40691cd60c60bbadfaa12d0be9d3415a5a22be307f43fa711c4d1008b419e3f986a8aa68627848736335a1fd12e335a1fdd818962ada2b4e21fc5958d0410188ef5399e3fafae,0x1b542cd4a6688b626ed1fd38b1b506359bd6256d5480684c349d6a44d2fa70d0c530fe6faa0d66b2345936a999b2c4af971fcdf0c6739ac5adda902d099693cd29da]) (by decide+kernel)
def stopd7_16:=stops 40 [0x192fe0971cca77201ab4fa110027e891fbc1086d11d61a961fc233f04bbc81c6f6c84368475a3524bf8460067e89808836f147a09bd01128c82e281fea351d0b4e86753fdd100b8a63e7d0b2afe2bb1cbba3a43fc2604259fd263edcc1bf7dd801d10fbf]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 309 410 [0xd0ae2fcc5c570a9b21033fa33583f82c962b042383f88160618de0c6b063380a870294320c063f80c5b08422580e46518a42c4c0fe18f60c7705758df0a870639831bc73a104af844ba92d55e8077327c1c7c18ae1fd035d895f5f740dae8ba3f857ab0b1f057380a9304fb834020ede40e361fc1adcce52152e1ee2a31225c1,0x2ba0c5381f3c791e0745b0c48fe61cb719c66070d23629c0c582ae2832ec196ee69db7996d3b6abdb0e2cd1b8883ab88864bb9eb8649b9a7f6e196610caf06518323d9f35c667c32cc1916e76c0cab064f8321d182195e032ac1f1e76c448dc329c1c1065195c4193ee76edd3b6864dad864b8324c9f8647859f0c8b730c871a,0x20d1ffc0dd2b819968c0cc71ba0cc30197e966e0b38e08c71]) (by decide+kernel)
def stopd7_17:=stops 40 [0x1aa65fc230033f0441b789bd01c28c97f20682ad3b88d5033e9f855504a28d513fc804153e844009fa25bcb2fefde0812e8d4f004ba3b51a17aaff711021448083101025dc233f040976de8ed417aa7f04bc06eed4d2080709025d923f8067e0880e64fef]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 322 815 [0xc34dc1a66055c79d070d68d869780d2b2e70d27588d3d0d61a4604347c4b1068d80d172bdbc344c2b868781f69ff61a160341de8b42ecf73c0d03067f833ede9ec33dc19e60cef7b570ceb460673833d2b819c68c373dabb76d0ccb2ba0dc38219be1afabcb03866d8335c9f82ae58ed0cd31ae586b0ccf2bcdaed0ccb1bcfff,0x370586b9a3035bc1ad65704359cdeb4106b195c04357c086ad9d0d571babbda06a98352c7a069b8239ec5710d47021a660d0b06818b61a239ab86a98f40cff0b57b1daed5cb1da1a9e3d3586a58351cee5a0d1f06878341c19f60d43069f9bb6fffe61a76b1daec9763b433ac19c6d6199ef6ae2588d16218cd6ae58ed2c469a,0x48444075713d86ad8367cae8366c3a6ede34364c1afe0d7306b18355cb581b160d7b06b784365c7ff35820d334361c1aee0d6b06afa335a5700d6749b86c98363c1b16570d87093885806c1835fc01af6035dc378d]) (by decide+kernel)
def stopd7_18:=stops 40 [0x1a10b62839b41b1a16bd7f7ef041a1cac99099d1a0ee932394afed3fd831d7f098af66755fd227d08c00afc8226de28f4136a07f504debfbef82257f7df0ed8ff640836deff6eff063b0262c97db620917eb2070a3f8220dbd910350d5520ff]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 314 820 [0xe0e1f01c36e70de306ed95c36fc1c2e0e13070780eae1c16e76c381c2bf3db86dd838701837fc1bf623d01bee561be60def169b44d61c786f580e2083821bce0de306db84377c1bb6b7b4da1b66b61bae0dd357c0dcf06e58371cae352d128777c370c1b7e570dbb06db836cc1d73b61b5e0dab2b86d38368c596d370e55e587,0x3ee1f0ddf5b8737839ac82d36872183871fb987a2dbda6d0e6707318397c1cb60e5706e38370c1ca60e4f4aa87258391c1c860e3f070e23070780e0301bae157037fdae1ba61570dfb07ebe25bed0df7071d92b41b9e578c0e3709586e5838cc1c5e0e2b071382df686f99381c0e0de706ef80dc307570e232bf386f783e1b8,0xe1c660edb076b83b4c1d9e0e1d962df687038b70393d1f157e7b70e53076383358763b58737a5543b0c1d7e0d6b075d83adc1c3acc1d5e13d2c869ec3aac2f3c0ea76b0e6b072583a9c189b875183a7c1c3a6dad074b80e9307478561d1610a3031769b4d8874383a0c1cfe561cf60def06f3b9cd61da6d0e47070e21cee0e73,0x3bec1c43bdc1de60eef5bed0e7f7b8777958872d95c3bac1dce0e1dc61076f95872b83b7d6fb439ede]) (by decide+kernel)
def stopd7_19:=stops 40 [0x10683858e836a0e16eed5b5fdb026c80384fbe92d43f0ed8257dab23f92d50b52808afdf9e1db04dbdaae4100cd5fdefc2203f57f7bf009f10d216406aa5c4408145428809546c90106202050122819d4388b90913278ff]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 267 801 [0xf5f33e76ada1d5e41d2641d06d741ce6e76bb4397c1eb60f5707a983d3c1e960e11c0e8f2569c0f4707a1856636303a2cafced879f83cec1e6e0f336b4e08ac0f2f47c3cac1e4e074d621ec308e6be683c8c1e3e0f1b47cdc3c5c1e260f0f0878583c1c1d07558deb568611cd718ec3e61ee29ce61e060eff07d38321d3829c1,0x8043eade87d383e8cae1f3e0f9b07cbbd08e57fd57156f47a2ccf0f871e81c2e4ae77f0f8300807098dcb6207bfaba68870783e4c1f1e0f8b1eab87c383e0c1efe0f7b2b8abdbe65aed0f77574d0e23739ed9c3a5c0743adf0e7773b49a1cc6b5da1eb600f0f5b02569cb49aae369343d6c1ee60f6f07b583d9c1ec6b5daae20,0xfdf7a1fb603f5c6e1f360da707e983f3c1f963d87e3841b46372d8b3710fc307df83eec1f2e0da3245b043edc1f668f87d78238af6e]) (by decide+kernel)
def stopd7_20:=stops 40 [0x7df04971012a9010122871172124d008942d9823bcbf8467efcf040895de411de8f886901aa8810603857f1078fdfb86d43f8460067e89808836f147a09b503fa826f5fdf7c1120e14fee851a0e163a107b3f980e16de20d20f7]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 279 873 [0x70fe707e583ebc8370e37267f6af77363038ec8f6204e962046101f007e39381ffe0ffb07ef8dc3eac1c3e57101b080b810137aae20060fe31b8705bbf8807800ac5570cb622b887fb83f6c1f860fa7482201610070810037a05308687ff840ff307df83e8d21ff6f43fdc1fe6570fd707dd83e7c1fde0feb07f38407f1bd91d,0x9cc3f6e208e0571043081f8119882628d760fb103b6bcf5711033080b8388c9e2206e10131bbfa8eeae206610132ba1e65b0fa5ee32588178407c211c102b25ad389d46b667ff35821ea04102b7b192d2b05988b44e392c5e7880bbd107e983edd8e355d5c3e4c1fde0fcf07d9b2168220160feb1bc7c3dec2026f4403c200e5,0x10731b8825841ec0ae083b841cc1b8e570f1f015ec41bcae20d61067083195c3c3c20be0f882d95c40ecb5e28de61ee20ae5cd5c414c1c413c9c1104b49a]) (by decide+kernel)
def stopd7_21:=stops 40 [0x3bd025e7f90c4beb84047687370fe119f82147b6f39aa359488358d3f804fcb202136a35843f8220dbc51e26d4fc4f23f804349f9620fe824357d04f29fc3fa095bc233f0441b787f44de8fc63a85ad5fcb56840f5ddaba7f90083a7d7bf0880fd5fc017efbe0892cff]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 267 1055 [0xf544ca738870da6372a51c909098c95ea3d920702f1aae3dfc3c7d46322f5fefe05573d41d8b0515c8a8552b964a982508e48ca0a93ad04ae20a55c049d6a9044af2c9d6849209da938d3710b014ce555d7a6d08ac5e290a9ea349b68a3d82e7de34455c03d5c239de36357bc69ecb415ca5410c62bcb164de3f22152ba66f1f,0x489a571976534c5951ff508e4a689f7e548f0752243747a4c62bc8159ab9e81c44203ab88a5714e21f6772d05730daafea102bab92af19252f542]) (by decide+kernel)
def stopd7_22:=stops 40 [0x739c63a0499c67efdedff043b052640e1f6f708108dce2344bb388fe118019fa26025cdbc1d65fd710387dedc204df46b387f08c00cfcd3012ef2471bd82350a3e810b4065a7f24999f4033f04bbde1c67b00cfd130136f28ddc9685f6401a6ff]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 218 957 [0xec226e5711332b81cdc10c67315c44bc1c413c5b12d8dbb71e1cb7ced91e99a39d2d76e11e2086e2b6ae4c341265a1ae2215c44ac224e09a6882580e22eae225610f8f3b6cc48dc94687041089395c5ced92ed2dc105c632311123088d8442c21ee571107087995c447c222611030710ef0873843fc6e21f6571123088f85719,0xdb4229e113b2b88222be115b0810537a1dfe23e3422961147089b844bc222ae11533304e78cd647b43c7c7c61b0e08a78452c85088a383888a1844fd1e81570fce6b1370ea1e3c906874b5c6c78f3044]) (by decide+kernel)
def stopd7_23:=stops 40 [0x12ef6d71bb85d482114c16dc3f8067e89809b7b680ddc1c6bf82e4fb21417d708073d0e7a1fc230033f34c0431b7d840bfa06a53f8067e08102cde019fa2602048b6f06ba07a502f6411c208f1439d87f0419d66f08c00cfd13012ef380916f60e720bf]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 239 960 [0x888c795fdd51a3a7bd5557743686af66e4334462c230635d7ff88c584461c25cee90ed042306571241aafb434dc91684437ffaf757117f08bb8445fc273f7422f611772b888b9a3d21408b7bdf723c23c0459c95c445ac20aee6222ae4f11430899bdd71b68454c227e571e6222bef43822c6115b07c4116708458caea4d6084,0x1db08eb8474c28dc570b62239e108dd95d20e1b8218c11cb08e3842b880e6e11c16238611b76b88d58082688cf95c46cc1f11a7106d119b2b88e1846bc23460e4234465c231edf9a237e11bb090ad1d11b708d9846bc20417dce47446ac234e11a3020b697242b48a68470467c233611973a3311930ed2df4dc8b68ea22da90e,1]) (by decide+kernel)
def stopd7_24:=stops 40 [0x16685215fdfbea10470807dd0e8e02f948c9fc02bf400881f6f6b786b687f041456de44544799043a183a087f08c00cfc1146de13b208d6b0d690fe019fa26026de5012addc47281154fdfbc15e411c202f7439f8fe09d4078a0229b0067e0a920ef]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 266 1143 [0xd1032e0b2299598cb57f6a55c64659abfbee3067d8ca725fb505b2d5f0d6a84d9694ab88470dcf438c169c0d5d380592a154aae4562abf16402914dd8ae53725552ae25c3630531196be96ed1d52cc388cb5f4b768ebb298abfa1c747522437157f43994dfd2d1a85828501116ad37042278958a2e5942557172a6ee2e708e0b,0x1214afd2bcb345aaab54ab8a698ae3a1ff0dcf759665b55168ae087442bca61b93e990d15c74dc571d52ae32a5126ae2214949abbaa3b410eaba6a334113eba28df]) (by decide+kernel)
def stopd7_25:=stops 40 [0x46002cc75c0b31d022cb33f740a12cc74a8b3770c1a7f04d9667d066b6f7d784603f5b7bebc030282c05fb021ec07bb323028ecb4c0a1b014ec065b6f48db4230033ff8c34a0459b7829d3fa45fa081aaade019fa26022170fef]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 286 1170 [0xc258612bf15e25760f9ea1358544adc4b0e095984abc5ea034ef4069d9e6e255612a70286d5b50e322a25462d87129f094d8215a5837066a88d2beefa7a3ad5d6bef3809f99a3cd57e77fe0252e12930251e128b6ea87ed54250e12830893f849ec53b438a0e0d7fa55df8c371267092d95c495cae093b94b6892f849cc24a69,0x2cdd099784cac24f642636319a02d6148b608264e132314ed131f098d811ff898b844a7c10cd0b368804fc38235406f34f7fe25d61313098784bac259e130b009f8013f0975910aa2a898384c0cbf897f84bec25ee129b205712f3097787ff82b54168825d612e7097184b7c25b60e257612d757a425a612cf071297096584b1,0x38d50099b8a56809f908ae93c4cfc2666299affc7bf894380c36e06d570cb622ba4250e133b099784c9c61b406fc224f128308e551311a1bea9094184cac2646311a08267e0113093f8473afa62b477855099d8127f1b898f8c5682266e1333093d8f67bc46334dcb6]) (by decide+kernel)
def stopd7_26:=stops 40 [0x334233f58411c2019b417f8fefde11d208d710d104cbfbede933f7db9867efbb88cfe42bb20219e88cd04524fdf3e1180fd00cfe92185ddfee21fe4042fa23302290fe68233f68839f5fc29e9397716297f7d784603f5b7802088faf]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 357 400 [0x7195cdd3e1ea6042c135f096f8e61e9e358dfd6bfbab8eb8847bab889ad84b6c219e0be1e96064f4623d1aae09ab84aeccc10573582106626a6111096b8dc139ab8269e10970ae252e110c7025710425265714251e044af2c3d1c0269e04a2c0881783d0c6e08580c86a990a0b53c4134b09a384d0cae9e262e4f0957428ad04,0x5a09c38197c00cde57744d7c25fe3987b5819ac3ab5fdd5c75c17bab8a0404bec6b96c3d9c0cce570135b097b82f87b184ddc0cc61d3dcf26ab826ae12f3080197cae08441ebe1353097784e0c026fe137b02b9826ee5728e097584d8c26be135b09e81eb6135709a9909b995c4dbc26d6571367212e702257961eae8c136309,0x4f0c9e277e13bb026de0dc4eac026e6134309678437c8104edc276613af086f83713ab00985855c1109b584389d3818c139f0a03a5713670aba0e2746139f089838103dcc226fe10189c384e6c272e5713872137b0339804e4c271e57138709b184c0c27161d13e1ede57f73c]) (by decide+kernel)
def stopd7_27:=stops 40 [0x810a202551b2404260903b4ea68d10550ea280914388b91af68d7947840edd0bfb5dc3f408f75fdfba3d47f088013f042635bc9820e9e3f844009f82291aded750d731fc2cab7910c821d341d2c3fac20c7840336c742ff2010fbf]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 281 1265 [0xeae62805ac2acf45e7a72588c6211667a7817d8b1538812a952398babfe680b1934e3b3ce98f3fe9bfffdc8889d1667c9ac36b98274057c9c026b0a471062026708ce3038604c6137f88a30441c684038cd7186e0a3b885acb55c42d8c955c0e8d6084a2ab880e6e084942a952d59d443c494cc54ca98950d57d51e878af2059,0x3a2359accfdd25da9494eba98bad098702eb76513ae49111e8ccf722f3cd60552ed30fcd30f75cd487f98a43871e66ff90e9c14d3243fa11c4ebb3df]) (by decide+kernel)
def stopd7_28:=stops 40 [0x11ef6d5ae1f772de87f04dbdb406ee0b95ee8565f4eae1fc10245b7835d03d2bf8ceeb2fad830fe118019f8238dbc1269f821d6f060d65f4b761fc230033f04b9b78436b2fad810fe019f8278dbc6029f41686de0d34077aff8ab2fa7551fdefc2203f57f009fb5fd1afa40edb8ff]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 312 1302 [0x8ebe847a623d161e3e5305ce7402ee42cf63d318d02c0e0836028f3b6020b84bafced808262287b7299ce09aa8b0dc78470585b820780bae20081612871092538a30d9b8148a850e2295d9335375113a935222f51520b8c419af341b8c753a4a0b57d4e47a787b6fe16ff3013f24f8c4f13c751ead152fe203cc4ffca39ed324,0x917444c42041166ee8948a1c044c1965d4e92083f5e611e12083f5960e8ca35a074108c0522a1438ca041f26a9ee22253124a8acf93182c6317bfb1e03aee60943289eb156b80bfb9db122a155c17280326110287d4a1c412410]) (by decide+kernel)
def stopd7_29:=stops 40 [0x1e69f5431f06147cf2117e3a51fc23b596f6c587f7d784603f5b78065e0bf6043d991814765a6050d80a76032eb31b1220571b782cd0a42bfd4acb79d6c3fa00558fb7b61c3f8460067e08a563eded850fe09b79404ab7708aa7e0afacb79d647f04ea0229b0067e0a9acef]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 233 1336 [0x98027e127c929e278e8bfc6021586339c995e63ff09773f4e5d49554332aed30e022690187487137f8213a43db893132c86544513d65fbd09883b2084d59631c9108ebeba0e9dfd3bf5d8cf72cf7c1acb33f9611c133f0c377402bb04ae57612084b5f41d4850aebe83a3b28108a212d7d11b8014cbea750254288981d1e8b37,0x94124b14c0c171904c442a127a631c32826204238085e18ce726d7]) (by decide+kernel)
def stopd7_30:=stops 40 [0x34c44decb31fb60985183187833060a8f03056d808347818382c100a3c0cc98f03028d80f37c8f608335f0ada32109a7f08692f33e3031ac34df4135d06ab1030630f0663c0c085607ad015b607058c941814628ffd]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 289 1361 [0xb0adb856cdcfac8a2b5e15ab02b4e400b9815a3460db80326159f1ac028b04fe36e03268c10567c81622b361597088ac9a58ac7855dc2b16115830abd855cc2acee7e59a2abe155748ac3bd0e2ab6158302afe157b0b880abb855cc5f8cf7c554c2855bc2ad6e62fef80ab3811962ac6e62f23cc5d3be026ee62f1fe70e57317,0xa70592c2c8e040b21805cc0b1f8163b02c6e3df9c9fc58cc2c5e162b0b138588cbdd01c0587c22c36161708943fee80e2161302c1e00f80b9b9e3c4a2c16160707102c06f7100aff801730afd80457dc2be60e0fb87c57bdce2b7e15eb02bce15e30aef838aedb9c064c2bae15d307c573c2b9615c71150ae1805cc2b7e115b,0x1687082c4615ff0b41b9fde7fe78f167f0b038387c164b00b98572c071059ac2cbe167b216530b2385ce00b98571c2b4e0064c1c0a2cee1673014574dce1f0e0326166f73eb15ab0b35b58b338456fc2cc6165f0b2db9c05cc2caed60b29902c9e0173]) (by decide+kernel)
def stopd7_31:=stops 40 [0xf03070582014781993088e8f03028d80f3474299623ed84cb60c2d84c9623e585256f608335f0ada32508185a1494327f066af6111eec025e4348890b202950121446c8310f17b08c7dd8033e0d78ffb]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 369 1442 [0xac80b9824242257dd3889b7ee089b613ee9db35510ffba038a49005cc1f4c01737149f7101c131049f78c0173480ca698281f701735b52d174a4abe59235643a698b4aa405cd051909400b9a498c194c44db9005cd28b6482611c901736151d52caa01d70ad2f1653522d74155356554805fc2999ac67b93f9aa80b9a3d3e7f7,0x96267f05c2416029833f80f5a79cd600c9a72d53e701eb4c787c754e2263c1245582161f38062116ac35882263e4e750f9c07fd3afad538c573f802fe4c44fe3ce28f019307111e00c9b9c3e6b15ac1038ad60321cc3fcf1e20fce6b118a9ae8901730e16d98a9aeb4a42a19a9baa61ca9daa2adb4e5d1d54544f5c2388b294,0x1353f8025801930b007addeb1fce1f901937aa920]) (by decide+kernel)
def stopd7_32:=stops 40 [0x185a132511f285255ec223df80434809420c2c14943fbeec237b7dd8065e67c60635869889bd9663f6c1301aacb8c40c0a2b0a320306302a6c3cc0408660c151e06042b03d68f03056d808350fb]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 320 1523 [0x4f9e3d354919194cc545556159e79fc43eb2a032601eb0cc780326128a46b28488f019318ade70e9986d655e701eb00c983c66b1589a63cf26b158cf3a0c007fcc6a00ff805353cfac4d314cd69882c49fc98f4b58a65834017f264c79ceaaf9cad6a017f4a73ff3aa51f20a6738898f2449d6480bfa7f194d353fa0064c96b1,0x98009627f040193080e2c082c98009627f39803261684088d1e219470584705806045608e20ca804012c48c72dc911212288623ac2dd3834ea71c8d0ab064e39cc387d304115c1168d874e2762181b25575581515a714b2baa2854baa965405fc2852553154c9455017f37abdac4a8193ae329afa9eaa100bf858552]) (by decide+kernel)
def stopd7_33:=stops 40 [0x200cddc2b640f3648fe019f966020cd7c1068c97f0798a653b92dd7f2e39f61a827d066af6f761101fabdbdd804bc9f1031a869112164052a02406aa5c4408145428809546c901062054d0f2020511f684cb50fb]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 484 1590 [0x4c4a27589224cff182c05305000969fe3f990a96a86b141c01930ca9fc5a473582a315c624c98f030e4901607e31895c78186200ff95808b403fe35c62624c98f053485ab0c04a2824c7e5a82e83721c922c021b2b448828086c6b10424d28f03939c922b9160113a437ac50b11ac0da393fa6ac0203460f3005fc991f298ac1,0x59355ce900bfb0ba54c5673a2d97ca56a093f931e2b01d70251f2080eba0b253351155309fe535b565524005fc9bcabea862982002594b05263c0ed640e4d61cea209fd8d4017f0c84fe488b4045e23c648f049e64fe2b064908f158320922816a40e414042642baab9fe453e600f594fe00960064c2c01eb4c791e4cfe4a006,0x5fc9ad336ad632e8c8862b9edd4a028ee7b7629b8914cf8f9943b979ede0aee431b79a8ca1ec56eb8fa7245cb236e34a16803b967bbceee4518e92817194c976bd6c8136d271b1820096005fc4c786272a296a31c10075c88f]) (by decide+kernel)
def stopd7_34:=stops 40 [0x190225af87757f740c7604c5937b78c922be820cd7d9111d05c52fe118019f966020cd7c60a815b4041a325fc88e0a34ee2894133afee82f2c199828d7db60c13f0519f3e8447bf008690103cd1b1a082e3fdc44085120177040f36be4172fe0f30d70ff7]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 317 1675 [0x52878cd61ce4b3154d22ee6f380b4b1bad2d697e8057dce4bb20c8ee4d691b01e7d71819ac1b1c089650a10696b403ec26b4ada9738722428081bf18cd4a98028e2de46304cac55ac68a27b241766b0fce23a074edb453da143b14c42b8207166f22040e6df24bb17b04d9a3b42cf11d18e0f145236a6ade7101c5a48d1592d3,0x195355cc16a60de71287e0a1d11f495d698b4115c91e00c38d6061b01e7972c780c983db80c9839cf050fca69988379c06fb1ca97cd4b5a1d306bbf88b64ba6a5ad9e74c38058ff38ee79d174d1d6e871588e725a2eda9634479ede5a5ad5cf6f2e44b5a0dee12c7c32876289ac070b085e7b774140df6bc1b1f]) (by decide+kernel)
def stopd7_35:=stops 40 [0x10205150a240418808146c9a1dcd1b220834686069fef30d36f7e7820cd7c10a815b041a06065fc23000667e08540f5afe0830e0a6f3afafed8f5ec1b6be9d9d0b868fcd2ef1008259e18b82810082151fc23002bf0c59af8c15010a81eb40adafe20164ef]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 295 1700 [0xc046bdc35e68f8d7786bac805d972d4a1a026e420911f0ba680a040bf431f1d8e976d4a5a286b5c00ab86b9c178d4a9a35c61adb0d6f84235b65ad2b68217e86b5c35a61acf47db85eb52c680cf84902f5a96355f9ede4e7b795711acb17eac66eb6a1ac70751f43377363e35861abf0d5d83da4d06abc11c571ab70d598b719,0xac28c6609ec6c9cee3043619e36e025ab52068d9186c7d1f1b130d8d8055c5b3521680d8b88f81c6bfc31f101b130361e8ff3db802ae1b0b0d83b9edc6c0c035a61aff047173eb489a16ed48dab9c1af7009f82e1a923573db8d799ff97eac46bbc35f68f0f817e359611aeb2015704706addcf1f4e3bad256822b048f9ad3a6,0x8f8d9d86cdc0e9acf66b0965baaa8364e5ce6f19ac18c7602ae123e361e1b3321e7358d97846c]) (by decide+kernel)
def stopd7_36:=stops 40 [0x61a67e59808335f18282151fbf7830d7f12bade1bb5ec1ca193e87ac027e36704441eb0481b3a7f0f58255f08cf8cfcb301066be1eb0ada3f208afe33d47f70efafe5c93ec3084faf7e117f7bf00bfde5bfe2fefde697f448fde0901aa4083b8ff]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 358 1743 [0x5a6a575bae3f645b19ae418c66eaa6b106c532fd344ae70475588b41c2d6aa75b50769dcd559a2b2d028b7be009f92f6e54c414b25c28898fc62140157265bcc64bff0235190157265b99aa518298ac055d2011fa63e900aba31362803ee7280ab8215571f4c638ed00aba32de3e8055d1f913144cf1bcf1f0055c9c1f731f19,0x6b22ba0b79cbf0f8692340d23e7c34fa6b40d9111ea4551b014d34e1ecd05388102a056e11a97f22ae83c885cd5203b34d9d511283ce1cf56b34d3d9a314b28207bb5cb850585a8582f3dbe964585a458f88582c943e94134e6142fe5672d3d1aafb52040bf4c42baa7b53cda7b340d32fd3645a02964e2515755074f06879b5,0x3bf89f6db7cbfae2562f3dbc147b5995e73f1a2d236be3f250be858ff3dbd155c5a56a94af8fb943d9643ca3245968da3baccaa80ab8f969f8d689a995ee2af]) (by decide+kernel)
def stopd7_37:=stops 40 [0x1ce80934fc10e814d4fef9f00c04b997cd36f040ad69e1bf4158abe2170c8d97077b0ff79869b7bf3c1126be0b73fc3265f464607da1fde281686be12f3fc3625f499a0ef21fc10c15af93151b2a193f804349fa242c80a54040855fdf7830cfe1bb7b]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 356 1794 [0x46088d71a0194c518cc46b116e9c11e702c7c4a1c8a659369d1d5da4a71463ab556a3603228c15aab51b0124146224a382be37ca73a12d5f5a80e6b08a8594e20be17f1890ae51614d79016c5a57882fcbf574ea2e58f0fa006bd25f2fd9fdb959f3b6ae25fcb963edc85fb5edcb54e52bd1250e99950a9a69880d792bca8f19,0x125f96e0c633d9da6b42040635c49111eb676a023b00c873821b0f26b4c2396f3188d71b76e9a1c4ac08b2096e0518f8221d8c647d2b9b86c64d618ce2b91f35a46c0424119caf23e6b4e082b62ca102b62c60712c89443ce450e1958b3ce6b0d30012c67c8ffe1a6b04173d191]) (by decide+kernel)
def stopd7_38:=stops 40 [0x281536ee3414183a7efbe23f5fccf2195f7030cfd1b361fc23001e67e1d147dff49fcd36f7e7826df7188185147a037760197b1f786847a9fc033f2cc040815be183328e06267a36643f82048b5f0bd8643bf83be87f0419d55f7cf806020c70fdf]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 321 1831 [0xf1512034ee78fa80d6cdb5f7b1a9c164af5344425ace353a2f155a65fca6c5a2eb4cd6ca346450068260a637f15c8f9ad237220ca699a411f12d620d8a62578f9ad1b254f3afca50d671b9e2480512f386ec63fffddc864b52a58837186e2c47392d03b040a25e708ff7364a0152e900920a31120a718a6311ae045328881d31,0x4860a2fd088fa26d51da064a111f44daa3b40c98f884a3b49728bf00d47d093824891f0dc81a8ad11ce4b0447c104ae55ce6eaac8b05215b710e55106b46d92e959bb038fa1e406cc0893b515adc36bef8b537bda76a47d0e6b42db2a215115aab962d94ffe9]) (by decide+kernel)
def stopd7_39:=stops 40 [0x7cfbf7c033f2cc0451af83453f8204ab5f11ca04553f7ef057afe2b35bc13a80f147ef9f6c01af82a53f826bf71881b33b8067e5980a035f071afe0b94f6118019fde61a6226de59afbf3dfde08635fb041b2238188328d9d0fe003054cfbf]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 338 1875 [0x8ec78518e9c93502e23aee56875adcfec75cc8735a1683ade744176cad7b74762c0ab5edd16d1379fffbbffc761c3b061d7f09436b74d4fa341d7b47d7ff39dd1d770eb99f46a1ed68da31f779d0eb38cf015f220d691a3ade4d2b4b8680af8d63ad633c3620057cea88d6edb9fce0eb3b5c63a28c421008eaf835217e3ac691,0x63a71ad10668083af60518e9c73441da020ebd9071cde7743a10d4a3111f1096808ed387671ed10a68083b462fc18c1e41a6b042daceb44476ac00a3876dc3b662dc76bc9c679a23b361dab03ce2038b67da3b4e1da30b40d2fc0c767c5f8ecd8d68b7349bce028e0cb734da23b2e2b51d9347c763c1a8d038ec990c688ef39b,0x1de30eef8757c4ea3bb61dd721dd30089416b30d1b96a11dcf0ee3875bdcf2c0051c1ce1b32d960028e669b2c4772c52a336d1dc347c2f1a1c771c3b86e71d86ce341dbf0edd875ed1f076fc0a311c634415a023b7614]) (by decide+kernel)
def stopd7_40:=stops 40 [0x3e7dfbe019fbf3cb35f0528269f693f8248cfa598081aacbe019f96602b8c7df059afe52157dfbea2fe2970cb7b8186128da308c9fd00067e1694fe699f965200418fafb684344c74fe5980828ad7c88a41856a8e0647ea367c3f8334ef862810fbf]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 290 1913 [0x6864c60ca706a225d94c1ab6b40d352f2a8b169db34747b76a5cd25088fa5cd5a9a0720923da34f3686e40cf26ad0d11ce4b100928bf1029dcd4ada5ab18e9ded4b1a5f95cd0745b9aa1d2bda02dd75575389d4208141b0053b0e9e4d5a1a8bf1902c7cbf0c972ad02f68bf9689141b8cb7ab11ce4b14622410051c2b258028e,0x27dfe538d5b358f5f2a64f14936a17383ff75866bbcd5fe036fb31f529872d9a47b5ffbb6d013f7a79b79c13ff515aee36ca081d313c9bce934d5d3428865223fadd46a6997ad745aef849fad0c35542e174a3258f8cc5a9258fd164c5660a8eb12a07f3572692c2f5f51d630fb]) (by decide+kernel)
def stopd7_41:=stops 40 [0x69afbe7f835f7cf822dafbf5c142d7dfaea8331b4a57df3e11afbe7c0166bfc101169f82851fdd52fe3a740b3a7e1d34fff18698141602fd810f603dd991814765a6050d80a76032dafa46ba0cd6bef9f7ef8467e0fd0418fdf]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 280 1474 [0xe7f0f7187b7c3db61ed7087b4c1c74dcec770c3d9e1d0e3b0e07b2c3d8e1d7b47fd8f8ec19d8e998764c3d861ebf24ec38db8f5d8719c1c6a7c3c861d7f0e978721c38ee1b170d6f861bc96a3d6e77c97fe3aee1d2b03c9642e7050c3592d7d1eb30f578bf1eab0f5384027e2fc1ea347c6f6c7a354ee70404fc32be97fe027e,0x3b0ec8f8587fe3dfe1ef708f8387c0c5b8dcd870ec323df60799c3b960bf8c17e5a0e06258cbba441e630a310fcb419730083cbe0518e8fd34196f008f7f87bec3cde1e5b0ecb8f67bc76fdb4d64b196b488f7b879ade8ecba335872911f0659c028102fcaf23e3b258cb1a44794cb5c820f7987bbc3da61eeb00f5187b9c1c1,0x7cfc3e7643e6e143e661e670f9787c9c23e661f2b21f330f31847ccce8f2f87c8c23e46763e5e1f2b0f378796c3e4611f270f3587c8c0ae28013f0f8f8423e360bf1bdf03e2e1f1316e3e1e1c]) (by decide+kernel)
def stopd7_42:=stops 40 [0x90cec42bd7cf8008cfe12ff491fdcc2ff113dde08cfdf7f02fe67757c42a191c0c21d46d487f01f19f880d0ed6bfa3fd1f7c24e9fc31a0031f3f6d38686869fcd0467ed17f0a7a3fbce0c8e060e1a1e0c3f8460044cfc296bf82c47d862df0fdf]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 450 1484 [0xc7cfc3de610369e4ff34663c30fe031f5717e3e761eef6ca80ef93822746d2c2ffb4662c0c3da52daeb8ff5d44ec66b1f5317e3e6e1ed36ca80d782bc1bfb331ae71ad1b07d3c87d2dce3f1f470d8d86b9c30ee5d5d95af041f43028c1eeb0a5ac0419834ae706bdc027e8c197f4a56e35e67fe211c775c822b048f9ad3a6c04,0x63e8f9ad1b07e0c87dfdce3f1f7b0d8fa3e311e5d5d75af041f77017e5791f35808fb986e7c334e08e08fb780668c3116047dbc818c407143d2e8f871f6b00c43b6541e970eca8fad8667c3d2e11f670ccd8151f420fb3823e1b1f630faf8620c08fad8bf43eae1b5703ea610665c0df182fc70fc36a643326943e86100d782f,0x102fc7c1c3cf61036de4fe3466dc3136031e3b0fc787dcc5f8f81879dc27c052c081750db585fd68cd9818970ba792caeb4ffa3c768cd63ce606319bfcd358836236c64335e43d561f87080f558bf1d8b08e3d87e2c0376486c8d1f8c18932eac7faea3d562ff5d47ddc0daf823e3356923f18844e9ac7e1c5f8eba80dd855e3,0x9c1e870eeba30bf005fc6b8a305f86838badcb637461f0f0f4187e6c3ba61daf0e538722c0286decfcb41c4c34a674673c318618a70babbdd5d40a3def97e3f262fc1b730bf6d19c30c4f97a87e5c9083f1e47a374619bf21be70c60fc9879fc3886066ec2ea60]) (by decide+kernel)
def stopd7_43:=stops 40 [0x1b5e3f854d0f23c4d05dc1044daf8b9cbf9e5ee29c37d7bfe8bfec4fe6044d3f8447bf0086901069d1b5a1b561fc12df14e1bebdff45ff627f3034e80b2a0aed3fac605cd9f8394233d58811d4ff09810967efb7a4cfdf6e60df800d10fbb]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 359 454 [0x3dcc33b6062bc2ec642d4e0c7f2c3b6e2fc7e7c3f8e1fc30fdf87eec3bc61db70fcfa4696c183b9e1fb70fd98780c23f5e1db30fcf87e3c3e261e8f0fd5872ac391e113ebab521fa70fd19daf2fc6dfc21ede19d70c63862ac2ebef716a3246d4f80eef876cc3f3e5cf234ae19d34b80f458776c11c2fd381ed691d10b334d71,0xd6851823fb608e2b6b334055b8c1079c101c67dc2ede358f5984bf11fd70dc793c7d4c20cf981f970fe981eab0f57847e1c3716067bc3e3e1ea700c59806f9c3fa6047e5c3d4643f9e11b8720bf1067ac2e741c679c3f261e9f0fd587e6c3886433c6176b24083d2e1e9b083ece19df0bb381f170f49872bc3926408088dc184,0xec201f7bec201b1be1bcf5d900bb5e78c70528ce62c804d2c803d650e108e08431003bdba401ee63ffef7e8ff79d900587fcc20420070900187ffc3ff60c7fdcbbb404d62eed1ff304714b05ec65c60ff78d76d00b6cd1feb020b6218ff3856b14e0fed83d673b6730f6d46084705dba7107f196f6c7f6c3fc60416c431fdf0a,0x4711e866e9c96]) (by decide+kernel)
def stopd7_44:=stops 40 [0x130bae8d0ae50baa809140cea2e5fc15a8fde491b668db14789a0bf8c61e98dbc5723fc5386faf7fd17f7bfd93107154fe25918dbcba23ec5386faf7fb04b28fe09af9e145b771f4afe361149efa27f305169fc223df8043480822682e77f]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 342 2056 [0x4e47e10b63d9add0215c265ffe257c0bce088556abe2188c7eef97c91024fa489ec263064062dcc067c9c8fc522b02896be450853041f83bb3cd0fa65775c84278050a6b74490084b01410857406314b17464d797083b4a4cd75f243841b8239ec25a121328c996439014746235e1444960fb35fb2e308a6b255bd2015f02ccf,0x2629fb5fd72223d199ee45e7fb5f27589654abaeb4c3f30f74e2b7182332d86233039e8723ccb721c0e3ccb721c6383ce6be9921fff842f85293aa12bec529511055a54472fbaf821aeb2fa8fddff2fa298832284d34f59138c5ce5ffcd7e3046530effe5352cf1ffa2930f69c5cc04fd5f9]) (by decide+kernel)
def stopd7_45:=stops 40 [0x916c009f85247fbc8693f44808bf906d814967e098f8c61e57fb010acf42925fef30d33f04b7c53857bb3a21efc22fef7e013e21a43caa1e4d0f22878f406aa5c44081454289017f7ef18bf9e5bc1025305ceff]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 380 2112 [0xc42d62167072163042c613d40857c8857c76a10ad8855c42a6214f0718e109197b214b57c851c42860744423e35909fabe1ec846c29719ac845c94a427633ebe109b820dc1c84cc425e6624a957ff0f46bfcfffd7c239ac84ac424e4332590918847c423621172ffe42166289089abfcc069d5f6777fff5fa1087839085a75cb,0x35f21db5cad21d3009f8871c043ae0874c11c21bb17c18c662439e21cb00c59221c704386021bf010dda3f3df451099884ac1ed383cc04fde90c1886dc436621af10d58860c0890d38afaffa43060868c433e108866c210cb8864c425e212739aa14218f10c5a317321873ff218310bfabf18910bd885dc42e64350e71c4885b,0x44564e47e443621eb111390a2a80c592544885c8888c43f6221f0439e4755558fd4d44886c442e220f1101b990fb8219c8871c00c58884c009fbd220f0431852d55d7d910584881c4406b7cd990ff8f5354062c7b021fb043ee08e10dd8be43b621f310eb887bc439e49eab6a11f890f58879c47e92a28878d7234877c47ea6a,0x1c70896c2086624496f488bc44ae018b0112980893c043768fc224b01119888ac0316408448e22432018b2088fdec7e28223b7a0446e8fc488cc9c8fd5fa445e4]) (by decide+kernel)
def stopd7_46:=stops 40 [0x512020c4040a2e4248f134103c2c2e9b3f04c7c756c7db857d8318799f8d158405676219efc60637a33f0f0a7f04d7d07467e3ab47f70afafe3454f7d1c33d10297d6da8fe41b40a4a224048510621e45c5b015abf]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 501 2199 [0x6b263f110875510886886248a63fefe8e70203d25ff7c263f27df021ac51350daa8211aa30a8695cd0bfe890233052880c58ad7d8fc255048ac5018b16afb1fa6cc914a3cc067d28f50fb27988062c033ef4a559a60a918fc062c84a850f69c5cc04fc71c52c062dec414c113e87b668f490062d211c9f6211c56c062c0271c1,0xaec8441911cd2ddae8a76f9a93d231ae96cd250916b1f846b59865b18c98fc21fc208d6a02d5b6e48a57be043da61563f08b683a59b42e5bee17e5f32d1423924134102b15ed48b6a019af8148a8518affe4a1ded50407b9c21ccec627c98d0208a6a0972c9148c80a58151fa1d54df4ea0886b35ad05fa7e58435821bc02964,0xc8a5c20ec6b8c802c6754a11730163460cb128e77e082db30cefc523883064d714e29728e08c739ba32f26b814cba59d5245a24210a894936af4062c49344c0a4552b964b45e785088b3ff9b58c571d4bfbfff54c7e03968c4122d661885f89f972c245248202961d924d63f08e6b30c16fb85fa7e5843d8221c02968d09f2e5,0x97bc55f883182450c051c9c96e8]) (by decide+kernel)
def stopd7_47:=stops 40 [0x3012e65f34dbc102b5a786fc52bedb70ff79869b7bf3c1126be9852fa5d90fef140b435f097aff8852fa4650fe118019f18699ea26fa598fdd04c28c18c3cc5cc056b093863bf5fba0dd6fa5276ba0c56134dc3043e41029c1f3ef404bf]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 350 2246 [0x6ab5fc73401b7040d90d78e6c7e47e129df131df003dc6aa72a102e3f52bcbe9a68572d978af2bc2a5f570f5e1026395e21afea997c63f57e19a491a9aa95fa628fcbf299249dfa71fa92f8997e49251ef84a70592faba72bcf7d73857aba70be320286af0050c5f92494d33f5311bef8879ebc639e8e91432c88aff183cd3ff,0x8ca51e488aa0a456073d11540c4b23cc4a1d7a4592479c675cf97ea00962fda60344fc30d8ca4214813f50301089b0f302d7c225c250fe9164224c2301a60b5d124638c6a08309ae8773412505fb5460447815a5095ef81da880f2fc66964d2822958ffbf88e7081f24a97fdf14ae5923f937508f542b164eff65e284aa56a12,0x10d6da2ac64a2aa2d862b8fa8ea06086e299a415f41]) (by decide+kernel)
def stopd7_48:=stops 40 [0x19fde61a6226de59afbf3dfde08635fb099052344075fc68283074fc47eaf90cc52fadbb0fe11800f33f7dff49fcd36f7e7826df7188185147a037760297b6866a9fc10205af86ac52fadb90fe08122d7c2f6290f3e1fc10675af907d3e805c28f9f]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 373 2301 [0x69d6aa48b7d573f9a87363fd9b5372c179f62d67debeab97a12d90d296633494e3f14d4ae8927cc2689f35eff7e982d773cd0fa60b5dcf04caf929ea0633365442fda15f4022e41fcdd629895c55f0d60b98451806cc0366975209a57fff844f80a1dd9217ad0e583bf40a223fdc3720a42f7421081439318848433196c90301,0xa57ed4dc6be117e779a08bb3bfab9f2116ea95f602be90057c967821b74057c11661e6e928dd6844201457d04b422040557d04b5e8844b48457d08342258a157d0805528f32753d331a2bdab8958ba5b7cd14a9e99ad750f6fadea115601b35ea92ad1378ff6ed4fb56af75cf929c56d50527b9685929ffd3c2d7f9b4a845380,0x62846d93951a8d45dae8846ba6325e54234c9c908cf21201befff08cb7ff75375508c7045787daf8986a4bb4dffff74d07453ee1a11862]) (by decide+kernel)
def stopd7_49:=stops 40 [0x50d80a76032c531b0b65afbe7c235f7cf8004d7ed0a40b64123f9660206ab5f1a3a7d057180b357dfbea2fe2975bc4e2297d3d08464fe80033f0b4a7f34cfcb29002147d7da2c5a7f041456be2b55fc75a297d6de87f7cf8051450280d7c1c6bf82e4bd8c1410fbf]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 364 2327 [0x5c04819d1e2840983847f9d04177f43313e1b0053b3a3cc202c047d9d13e4936af924b83924d80c969ed08492e8c0d0220f6a59249bca1924784248b011ee044a79e31201474b6b501470479bca11de960dee215248757c920c11d6083f0774921c11ce101325a67ba2124180238d4aa08329ae8092358237c65b53fdcfa02c6,0xae0fa1c932ddbb4931c249860e9c24c71261892fd191fc94248c495eaf9255892ec494e0e495628a0123e08e4b092dd651048d83fe0824b33a12c92bc892ad650245c098cd2598ed74508810155f412c24a74606b0a20418ed52d0f3080b01226744f828207dce121e76313f1f92518090b02ebb1d28840d8241ce88927cec20,0x14921c4a66092f1297839b8db252b0725271e88aaae6e83929195c966fbdcb660bcc24ac866499e12251f128da3f2517009f8944de9287a3f6b5013f2250b57fbd692838940ddfc93fc49f624f74c140a49a624f31277b992758249cffc939d18ae3a97f7ffe9271abe126f8936c49ae6b5e750e46b4934d5fa55f605fac933c,4]) (by decide+kernel)
def stopd7_50:=stops 40 [0x5247f730bfc44f778233f7dfc082155fc482297d687529fc07c67e20343ceafefbe1274fe18d0028f9fb44d14fe68233f68bf853d1fde72fe10714beb41d940a5afe0b14f7f1868b31f18698141602fd810f603dd991814765a0428fdf]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 372 2331 [0xb12bf8a6686234407c776d8fc95ec28415a20062c4ade255f03351f924f835cc1417341547501af2615ee9b1fa08d024dc7b077595f635e704f9556abe218b2a92c95dccea4ae61256f34a84ad6256735a92b183fa4abe255b076d5250b2b92718955c4aa6254f37a92a58392a3a4a1266964a869253f129dbdaf929b83fb5f9,0x60b980dd81770d8fd00684b2eef508e08baa2fa884093fd5fdb50ee5a893fc3dcb4093fc4b260447834964c57c4f06c7e4b1e258709e92bd9780daf8fd855776d447b6bc256b08408309a82592c7895dc4ace3ba692c58077d1f920d0a5682274c368881785acbfee9a1276093f00ef84274d64b0e257312b18258357f76d093,0x25cb0965c224db225af00a5947e822dace9d4184d66b5a0bf4fcb086b04a78052c8d6126ba3f1108231a2186d10c4945c8969c27a4b3655e128b89afa3a84b56094b00dda3f291aaf1fee1a4a2e8fc01bb770d5dcb511edaf09430128e05d3dd64b4e2be12d1abfb9684a18967c8a5689772d8fc966c48a3ac7e9006b30af88d,0x24df08408305a8]) (by decide+kernel)
def stopd7_51:=stops 40 [0x10c6de0874075a7f5c719ec12ef2471bd82350a3e810b40659fef0903a531f3e9640467b42ef86e181640452943d686e08fed8a529dc124050f561b7e1fd6302e6afc502159e88ac223f585fe130212cfe931f6e619fc464867620533d16d8bf00118fc214ff]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 378 2143 [0x4976c12e1a3f2599a6bee17e9fefe492619612ae095f00a5a3427ec55d1127990842384b7e8fc910c53849de248f4647e12b611282bd6de3093ac4bae0922c088fdc3ef9ce12ae25d304b768fc9076bd4cf5f70bf2f820512e7912738972c4b8e025c3012df812f496ed1f92d9a3f44887a4b6e2bc96cc49c623c3222574a8c1,0x97cc8945c4a361261310d58f486cc95c944c1307825ef011a7920f2f84a1e3d086bccc982c4c0e260312ff897ec0784bee25f32b9ae4bde0496dc4a16125eb11e3887bc02434e2bd092d98941c4bc625d720972c4346121093fc4a06904971c433e8c24fb08123f13e22598682fe592f394b4e127b8978c223fb225df00a5927,0x68e13198068c11c45bc98ecb1c26370c7098cc91ccf80cb8cf827a95bc11e9317a3098bc9c262b131390211c74d69c4ea35809311810d8029d9d14efd74238df8bb4216b2623730987de87b930f8402a5d211051fefb928f947e8986c4c2e086dc435e4f125b713078]) (by decide+kernel)
def stopd7_52:=stops 40 [0xc5fcf03156f68bc2871172fe0ad47ef248dcf1fe0c52cdbc2c685e346e6a1e653f934cb383e6f008693f2c80843e87970dcb1fc027e08cfa9fd620230116cfc142598e95166ee183074a1b92591fc23017eafc1165de0e9053a1b8e8dc5048068a02a41d2ff]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 206 2443 [0xc11c265b462b424cae56097adf625631fd7947157885f4e57a045f363f0af2fdbec07dc95de386036bc994cae51c1660b4c26d7c66b55e1acc36932792b8623445a10b3caf41325bd762e6d1caf4e09321826470256f8c4adf1895bdd04098fd19efb796d5a44c7e1f7dbc539ea56f08e1321a30990c131fb98708e4a72deb1c,0x23584d1626872b9ee309a0c133f91e84cf68cd6bdd791a1575e4cee12673085b1099bcae04cd60266713318997]) (by decide+kernel)
def stopd7_53:=stops 40 [0x1a67e89808936f046a042d7f4ce17d3cd8fef3e113e21a4fcb1037412179c0a23606ea3441d4188711721795091fe0dd10be9ebc37440a4e313f844009fbf7965fc14a778314123416342f1831504b60511b1fe0c518ef]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 383 2467 [0x7ebd39e814d6848e6ae9cf44876232efbac0b05a2895a8089516518c3354282a0a6a9cd5789d14854954a54649125555ab6535603ee162a0af0646401f731456aea5f407dc15f29a6259b2f94ad4c5406bc15eaa66b31935a364a9e6035e9af4864046406bd5e98035e42a16b5723539a15787b4a4425eb673d8cfb5f2996f90,0xaff4835bfe9a6245fe28beaa4fd0acf8218c8d02561fedaf57f2a32aba95cacd4d4401a5f03c856335e41200d13a57674c76e557929fed0af2535557d84d4c8b1a115e4a6330415cd60853896b3e9b5fc95f185f1988014b0ee3359f4d1002962bdcaa525538eeb15ccbfae733bf9457b175d48afaa1af912533df102ae2268f,0x85115ea55fe12bfd036a96156466bc4425f]) (by decide+kernel)
def stopd7_54:=stops 40 [0x87368fe01868a33f068afe13f70beb77c3f8053634cfc152e11bba1fc033f7d79a67e89808636fb0817f708ddb00e8a7a4fe69579e04dbd8385edbb21fc030d1c67e087708dd70fe01869733f075afe10d70beb7543f9a65e0815adbc37e82b1708dd30fe019f9a24e0faf]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 250 2503 [0x3daba6aa0af11d2d27932b85793c791ee309e2c075355c09e1c75b55c278b227872000f1d8d12bf3145412b17bf6bcbeb9db35d584f062bd57c7885f102b9dad277f2e76c9decb2a5b8f277f13bd85247a8c436c572777076b45703b9aae23bda4ee657104f68bf182ae2b6a2aff55aff44ebe175505793b790c70f06a917fab,0x396c2af6336bc9ecc1ce8693d7957cbf64f561dfb45525bb27af13d58148adf18ae25f2bc49e9d5eabdd829c570be7fd23a95ee93d18ff81d0d0521bdbd3a7fc279f1ff3a1a92a4f365613cb82bc157825aba95fdf617e3]) (by decide+kernel)
def stopd7_55:=stops 40 [0x12fe517725893dac4848203468844119f82c57b06db85f46da1fc230033e30d33f44dbf830116cfc142598d95385ee589b28d0ebcb23f82942383e7e7b30fe118019f18699f8295b782fd80f757e08b36f6c91c37d12d90226ba3427b04ff]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 394 2541 [0x6fc082b9ac10c617edd557a698150abc9aa10081d2842af19ace635e8be8db54a09531ad5a90a9e99508e343b16f36857a2ed72895c228230d8295f25f57461b65251e50e9a459b2503d96bcbf346ba54d34d24f5d39afaa1b9e082761a870e5b489bbe014396c48ac0aa6aa9af09af912c608ce0a6b0572b5473af4e079af9,0x82f7daa9afc05aac4b221eae84a7a9246aba12b124157d4daec912a6a8b3ad7a01af0a358210becfec5ed67553c20a25fe7c2a32dfed9f5415e91b57b8c4ae4a46d032a2bd0ba524be20542cea8a96bc4becc7d93ea9e2e52fc8fb9f501130b9653c285f11c57d9b59f533f576f2fc8d9466d73f3da144bf23eeff6aaf9417c,0x73a46dc09a28d611034a0efb7b813410ef4877b939ce0b10ff0876a335cb18e21d10fb0840a14b543d4a44d81549e496aa44d07026841995c1048da0ae9c5295aaaaafab5ab7aa4ad486406bcfeb02a604d]) (by decide+kernel)
def stopd7_56:=stops 40 [0x8f2077925ecf823f844009fde4348896f2cbfbf782097a1efc025ede147025e2e943de804bc4769fc027e097f28f13b83357d088f7a012f21a444859014a8097d4085175047a125e4f7684cd43dca08ed7d005fe244ff]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 507 2583 [0x325d105e22758833189d949c110d8b14c40ba94b454694a54ad631732f31537539541594754c4dd9215522629448196330a1ce0b2d51094620cd626ea61b2444d374534d020045c208ed151b124639208974885a09231c518ea82a3602a4171889e683718eca69889e7247c64a714c63a22160653821eee71107210f31b91d90,0x7684b3903a8bd0a9443bcef32f913a21786c42c91d7502cbd310963082ea2f8c190ef73a24889f41d742392e71c118e08c706310ef0749070bcc954d551d4778824ea26eb2a324903950486a9de73ca718eacac624ef2152d52441b4e4ba3b182c3b5113cc941b8f44f330a4aa49aabb2730586aa93542f41b8f8c91d1514954,0x4a0498cb6092e8983394c17106248c714620443d18245328a5f5ca3a90a012d614144737443dc3a48b241d9059e808799d0bc10dc78ba8165e0a684b4374]) (by decide+kernel)
def stopd7_57:=stops 40 [0x8c00ceef30d31131fd609bda0312d050fb9b7b47f1d8804fdbd63f9a4fcb10ec4127f066abe113f79f7df7bf009790d2225fcb23ef822069b7a51bce0de520698ba50f8a7f6f187ef3e015fbc40ef3485b51fc12be801def7]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 422 2659 [0x73045ee814ff84a7ec99a0bc47a2e8b985e53eee6e814f981053de403e808efa53d651853ce0a78c053560529de7394ef8a76c53ae8c74446c9c4536e3d041b4e3a3aa4a74c229cf014e5850538ef5d29b314e1a7d104445e11c11477088b8a6fc221e8c740a6bc829a727ccbfd128a398444c537618e14db848a6cc93e535e9,0x549e74a388360e885496f44e8548e0741d3da71d43bdd10a81c8138a87788254864151f82a3b04739951b8a8cc545e8c10448c12e60003cef8c74a7dd2c04e38e8ba54060a8ac544e2a23083183e59602053fe12a1f271d2a1b150b8474a84c82a0f08e8b985e11c2a0b3a1780bb1828f6111f04b78bc42053e6d55a540e2a03,0x8484f6f5138e014408eb8a88eab012a14639a854d68f0a99c152b958115d1007eeaa11c433775e74738f2a633a3a54a632952f831dde545d428152d87b50454ae74a94c252c620d6faa2b06333f7f5420c5084088360]) (by decide+kernel)
def stopd7_58:=stops 40 [0x18d0bb8e4c7f10bee05fc42ba1776f98345fe7685dcf8e1ff422087cfcbda00db5ff827eab42ee5ef1fc2ce5fe80e9aeedf10fe1180342bf042e946857a090917f8c9dc030d3372ca40095dc231f6e0186980b431bde51013f2ee019d966023f7a011e50ff3]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 379 2610 [0x2db997aaa955597a2152f825dca6a1d554aa9c31c427ca6ec0554676538829b727c1d90aa7c54ae114d984ec89f9074aa6c274a94c535e0aa5d2200c7a40c59caa4c54de3d0aa3def2a8b4a1062acf4aa1c5506957ef2a7f48b97cfdcfca9ed20b0f5829ce735a2a6f05356b64a746dcba0b2a7714d39054e691454deb64c60b,0xe953f840ea297f094918067c20556e2ab746153190a45e0858a2a3a2d3d54555c2388a82c7a3a5236006fc29092b05948b8016b0cb2a9b153b93348bc11e89471d29130040e11d04a43c841882c51884201e6540ef4a5ec9e52d62ab305216013f3bcca80de94bb914b38aabc14839ffba255662aaf02222a97153d9022a7315,0x238214ff93eea293b002964e083bc415438238526e74df2a8302150f8bee8cb95658a4dc558e2ac315eeab0a9ac543629cf14c39150b8aafc1499806ec0ac0a72ce9497810542ef5d74aa7c54ce2a4714c184a4ac035e56541e2abb02b115098a70cea2927003be10a83d]) (by decide+kernel)
def stopd7_59:=stops 40 [0x9daf60f104fa7e1811fdb03e52f85d4bd8067e0813edbc31680f95fc31e3137d85fc3529ec01e67fe8bf8204fb6f0c591e07ca02dc7f3c18f4dec0bd8463eec030d301027d83b3407ca063d3d839d809304fb3b6fb9c4f62bbd0bbb7d43f9866f11923433b1c993f7de8867e0fb01a0fbd]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 327 2677 [0x596c3431c162e31ce6ea5a8275083388a90c5456253e4b84bd92d4bd5014b15eea70a8fd28ab7cea4b5006aca5c31081571a30aa4c22a3b151389b6ea5a9ae9de33ba330aa3cef1156f825d354bd5d7009833a255161151b8a88c497c971156d92d4ab5c55a62bdd2a334a097f16ea9d097b172b5e11c49c2acf1ae545e9e774,0x80656362b1306239ba1958d90958b9dba256260ddb620840602c030441808bb58561e2b0b157f823819587a3030cac2cb988ac1c7a560646b2aff5b16b034e0719ae30da7038cd667ac7038c2afb1b00c1466bab12ae70832af7732af3272dd076c3f35957783f358061f8c2aeb01957383f00edc5c0fc638182f181fa72dc48,0x9c0c13d2b1f5b76ad3883f8cb72b1f465b]) (by decide+kernel)
def stopd7_60:=stops 40 [0x241481240d3fbc0409f0539f3d804fd12021d9a37fc1f2c7f79f00afde43418b5fdbfa3f2f88fe0cd57c227ef3efbef7e012f21a4448081f28dfb1fc223df805fef23f79a5fd123f7820c7a37e4240c7f0c5a03e4a2be14d7f]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 301 2760 [0xea059fa5aa6ea1ac0e235c0ed8866ba7ef6fad74e5b13972753150c93b59d708e20401f9ee2a56294724dd4335e6dedc62243f9f710ed9ee076c4edba01cdb18c0c3a6680c46bb74e076f9ee0c848073aebdc4403481727bc648b24412e1f83b057b81bb0faf7769c0c3bb8c0c1608228c40861f41f896c2430e06ec03f503b1,0x42eed81c8708e20c0e6b0c90328e2f7030f70c3dc4424e21062f744fa12eaea9a72e6ea7ea27aebd14e4a73dc1f710327b92206539]) (by decide+kernel)
def stopd7_61:=stops 40 [0x8463f26d9fdfe87347f009f823fc602517770787068059413e8e0b0ff09810904fb0be64fe930c33788aec00857a09f8485f31fcc2ef117b10bee004fa3824013ed11c0e3fce2ee1180013e88f9fb8147f058af7c013e9fb80c7f54bb859c13e9fb8043f846000409f3e7e9057f]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 338 2767 [0x6be4e0612fae00962bb7057062f95ada466e52f5974abcaecdee575e00c4853883518bdc17b8573e18c10adfc9f91671c0c18cf70bf20b14b54d72bcaeac574ef713963034e062fdd414034e06280addd31822e5c03f640318e0628c46e31c0cdca381db947034e5b8c711e876e51cf70edca381dba703f64238bf8686340607,0xcaf9c1b2be30a319883106c515ef82bdb15eb8457a62bcf0a2bcb15e386388238842de1b80891bc60829714830201051fc5786011da704146e8449d820d8a70318e20cb72b9715b78aefc576e00e3032b9315b582bbb08421d72df4e07183efae0571e2b6727030976fe577e1057164f95b1a4aeec3372cb97afb80b380ae1c5,0x2beb277c]) (by decide+kernel)
def stopd7_62:=stops 40 [0x295011fe1e3389ec027e89010edd1c363f8edce27b34bfdc44052b5ddc323f70b870a9fdc263f7de9071fc223df804348097f941bd5ec84a1c223f804fcb2021daa1f447f1da9c4f6111efc02ff791fbcd2fe891fbc12ff2824afb]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 311 2801 [0x39460816198b08c02585e2c2b16138518220b08c6cdc480dc14160f839960da5d4bc63b77cd386c2c1f00b2c1b11e11c369c94e160b85bf92e58262c0f0581611996038b00c08726b892eb5a2bff0204afec492eaca3857ee7615f9a5c238addad64a7279c9739bb52eecafbc23d0e463c5332be715f1bd05ce43820045c11c1,0x1163b94b858e612c6f16358b19d2eacb18c58be2c5b058ae8f03f02c530c7031df2e9d8c12c53273985e08411c14e161985dad6204b13c2421464b6fe27dda04233c3df442041166e9080dc1f539e87a8102c2f20110b12c588e2c4328c2c3f161584315ac4b0ec9c1d60961b84161]) (by decide+kernel)
def stopd7_63:=stops 40 [0x276c228946e613f78807a944ee0f147e019ba260280dde827500cfc10c6df613f803ccffd27f3c099bc231f7601869809bddc62061464038dcc1829ec033b44c04bee514787ce6013f0467f43e9870e81528fe1e3009fbef0948ff793f4441e32cff]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 277 2846 [0x59729b9a96e28c77892ccab5ca7a88b4ac45cd8a5e9c0d32459ac0653920a504111e130e48e0931884a3bc22c64b80bb2331e5e250190926587308e29739805f425c44330914ba0d8a4e4b8b4750475e29218ac98acfa82a33c633229057725ea1b0997992ca6991ac996314ae5a2d95d923859f2a60b25d89a766d9a67b2e7b,0xcb0118e072d382c125ce3820050c289af2e258c10f91406520e451924664a9c101d603180508e0ceb4e089c724a22e]) (by decide+kernel)
def stopd7_64:=stops 40 [0x10cfc1f6f19e8a05045e011fc25fcc2ee217dc0bf88557768bfce4ee11801133827ea9770b3a7e1d34ee118019f829d811104bede2441f5d1c428e1f2047d547f00cdd13015c602cd2327700c34cdcb2900267708c7db8061a60228f0ff7]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 298 2869 [0x4b8ec5021884e3825a3e949157d4e096a9b985e2eea5a9e098b0219a3543c60bbe65aa60bc4f47996a7916a59f556d42d470738e072e19ec0348e07185a6e2d33167d8b3dc05a86109f971d8c2d3f1679810889f978c2d3b4b82c8d3b2d37084bfb2d332978d6b38e0a92d2f169590dfd05a4ef7f39e8605a460440fd8c8733d,0x4c9802ab297d7025b04c7a3042392eb1c118e08a5c431f545449c2d7716b98b5bc05a4e2d6b08b40c5ace02d634b969f80425c170508e3b012d23167f85250bea6a0b8acb96af82d5b5796aba5fd882b54eab1820825f596f4e4b969d85dd7d8470504beb28e3b014e08c706314b886211cb78bb16b108e]) (by decide+kernel)
def stopd7_65:=stops 40 [0x1131fd6097d836533793ed925edc563f8ee4027ee291fcd27e588772093f8447bf00869010afd1c4e7f71287e681348e231fcd02493d844009fde4348896f2cbfbf782102a1f6417dc02cabf8aed3bc2604259fd261866f11920dd807820fbd]
set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 310 2910 [0x10708e0b11edbfa0894857e82088581d2b016245328a5f558e8a14f58a0eeb92e48b25d93d101dd0fba25ac382983b2cbd0776587935a11d0fab913a2c0e9c118e0a700a2501408e578e072e0dfe4fd4263c0157909f9f5728376b2f5e04be8c42a0b2e218843cc0b563116e8565d397aa325aa7ea17ca1520a0dea8a49af979,0x49c740c58e84861dd46b158218c700a1ac5c56086824d8ba10842104bab1c759d0bf44e920e83a6b4e3b189596e123183250e6dd2046b90451ae592c]) (by decide+kernel)
def stopd7_66:=stops 40 [0x44c7f68224c14da0235021680b709aafae370fe619bc45760d910cf5212011f985de21f60d910bea424302fe3bd06caf6e35068bfce06caeee330fe88233f05883657b7188ffc13f540d95ddc5e3f859d3f1e983657b71687f08c000d957e08bee8d1374123f846006777986890364feb]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 330 2930 [0x35eea119c43bc14e2d71d8c4ad3ee83a51c1602514bee89ae4d7820ea8c42dd425b2a0d63a0b12bf5d748ac5c2a35884735ba0a71d10b0f4a81586e9c70587d5ba208a3103ac3e11c76dc2382edd38805823db708e3b6f182edc5188420b70f8a9e0ac377ca11a815d96ae41040587108a2100631c4e887ae9d4e48b25d28e2b,0x41a7fce00ed8e611e203b68f18e070c098c31fcc02a16dc3a7f1884295f3af240412bc0f883106c04126bd323e314871821b2dc5381c61b8470dc63ace09254fba8059d18ead7f70c44514be6ba5]) (by decide+kernel)
def stopd7_67:=stops 40 [0x463ef4037dbcc7f69a6fa898fed04df65126f229b40aea02350216890f405ba09109dbe8447bf008697f448fde090a20c24c4274486826175a242c3fde61a24dbc53680b74c8fe118fbd00df6f31fda6826a48ffd]
set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 446 2936 [0xde2e1b170b8268c0607099b0941b471ac27e191e2e130190ef4719c201041a52f9f5829f82e0f1ad0ad334ad887586c79c0c23883629fab0400cb810fcad38ad67c135a0c10ec6c14e013584012c00ed82e0b1703939ae095e5c0610604ce10076c6b2dff0806bcb7edcf3e00ed9393185bee8f0b7cc03b638e48ae3c565799f,0x233fce1b2e5f172d8b95c5ca6007ec099f13f10691b10b93c00960b92d9f13f23e305cb91c5c860c04378e20d622b58e062c116b5ce087636032e400e38325d18200962e3f171d8d72e374667c324c134e032e3302404cf8042e2f09a26817158cf880b89c205c4636346d0b87c67c1a4699f05818ec4fc44fda56bdada09a38,0x19707ad0b81737b3e5d3e2e9b08032e2e87172f95a7e900cb8ba5d1e17499385d060b96c81700197021f95c786ad233e5cd6017133e5cce0f9c065c7305e3d00cba3cba3c5cee2e63172b8b91c0705cba2c18c7a0b94c5c86402fcc385d0e2e8327e47973f80b9ec20c40b9dc71c579fe65ce62e6f03182e5cd62e6717318110,0x10038e1090b9d5ab0065c5d5e2eab4667cba9c20cba8c6b8ab0]) (by decide+kernel)
def stopd7_68:=stops 40 [0x1880815dce24a205bb05edc7e3f83357d7bd0880fd5f5ef4027c434bea25b4b2fafda0901aa97110205150a202551b2404188081471ea0b7d1c7684274486a0fcd0fc28323471ca0bad1216498fbefd]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 620 2988 [0x61a1170d8a0092c064c786c1747594c192520aab12417182e2184704360ba40b18ccf92193ac360b80a699cf0523527982e93f0cfa05e538299239f35c60acfa245d2d6329f3939f24012c0b89f8624802589cfa7134c45c37206298267c8f11ad09b05c404941b05c12492440ce7564f3161b05f588ac16020a4e70342f1e6b,0x20726b0065c1b5ce317d40c3d9f174d4e7c04300f896d4cf82c0f9c098c9f873ce7c9004b004c64fd30c360b8a6269a69fb974a9a68e20aa4aa7ab3ac81db540c534c140025b3e052a9fc66b0c63891d57d527e1c17133f251c10d82f19ad462b41a4c4fc91064917208e79d61947102b148e20f9f5c62624c4fc14c527f22c5,0xe413dbc70308e49bcf5199e066b0026704e7c4fc313350520aabac621431c4850ac1004cee2f964071c488b0a694071c4ea62a7ea0cba99f263c91026b0089f91e9808135a0b252b503954d58c913735110924e38a53059fd7a550314c4002589d4125640e4d681d70da11749ad494ce7cf818a84733ea305c64c549140b57,0x245dca08b6f0916b111ac31594705821a0117126e310022e]) (by decide+kernel)
def stopd7_69:=stops 40 [0x95f06aa20085a20f40216310fe23f97ed0bf24fef30d36f7e78224d7c536815d085a7f088f7e010d2025fe5032d7b046807582809fdfe84047f088f7e017fbc8fde697f448fde0816e8e4102d31fee22042840b780f7]
set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 432 3096 [0xda47864d8d606219a1b735808473d89e01b7f25cf6ca0a44493ac884c267c02258325c507e083c29ac2497107e8412ec9970a282b42f6277ed6b04330dd4b81bb52eee68a98ee38e6099b0223837629cb29ac338e069020cf90fd0a56e32498c044306208e204c392491dc821fc6216b3d80667e67a6feecf758a72430045c1b,0xd109f156f47a2ccf052e8c8a30446b4e0a70aa68b4710622ada61b4440acc4684832095db30da47c894f432a5a21bfc4aa6986d10c60ab18c4336e4368b698a2e756ad319c96c39329ae21feb10e08913287ac23885e6b7fdb02ef07064b61809bfc4518220e34211c176ef1c0f3d4898a400bbd1818b8d02b923e4d60622ba7,0x4880c78055cfd12dff11270841e76c1]) (by decide+kernel)
def stopd7_70:=stops 40 [0xcfdf5e699fa2505741123e6f7bf08bfbdf804f88697f2c8fbe0901aa881062fe717b72490235c8e8e451fc16292811abd97a43fde61a6defcf0449af8a6d02ba08d41a28fafee431f821cfefdcbfa7f7fa3373f97ec3ff8410b34ff]
set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 326 3137 [0xd58b94dfe1f133561c81f91119c6685d83ec3137ff38ac666ff0c6450220c667268a42110c55966d2415a2cda80f8986593443ccb36998dbfeac4239ce43e11c97aed84700a250f7d04110b03a3d93ec64b13616f0dc4e392c5e7a049f63258b8d02b923e4d64b115d68d23c329c6b258ce33039ac07d08e11539ee4832e79db,0x17fa010c76c92bfd238ac4086334c76aff90ebfd354c76e9441106853dca992850a33a19dffcc3f1865a292988a30441c68643903f2291c0e41103e29cdfe22144c044ac089e02b3073dfec5728e339312a140f8ac71d5ac9744912d66ea3c]) (by decide+kernel)
def stopd7_71:=stops 40 [0xcfc10c6df61020a9fc231f7601bdde63facd37b44c7f58238c060a7b08c7dd806f7798feb34ded129fd728137b090a73943184792f609b7ca2429b3e7b009f82341a1fdc05ecfe5ff3e87d47f008693f2c808ff0ae9c4f61f524ff]
set_option maxHeartbeats 0 in
theorem stopl7_71:stopL7 stopd7_71:=stopg7 (stoph 410 2972 [0x396011707e2a30045d22e21827874dfe638e1488049f7763173c6231bf1afcd18e18f7f431bb07018c31c30af742149cf716831bf67c4c6ec61b6030db098d58b68398cd8c6dc636631af7a61b608e2ff8c4632e46d386356031a74618c9ad98d197a8f618cf80e91b319b18cba305cc64c2b4631610ea30c47c61d6042631e9,0x582e20113c418f1938646604c8bc8c8ad6f83331f7063cef731df19138322320cc87c6b88ab031f37bba643604c85c642642acc76c6ff90c83dee8566416320718eba5cc71d37fc32030e98ff8c74c1f3af70c7ec1ceffdb31f718f98f731ef063d6bfe639e0c4c79d7fe3cc72c62660e18f18431df18ed8c75c63a6744c73c6,0xc15c5e66015f02298f54145be801d721213f9cc8bcad5803463263064beb68c96c00bf919198c95c20c42ac068c1eb3197733253192785c05fd180346464968f8c323b2b0c91d188170420068c646e571e1eb319308b81098132430801a3020c31ef478a01a347818fd8c8fc18c7989fadfe60326bfe191d8c8dc00258460a60,0x1d305f179d8058d19ae2628630ff0982d8bcddffcc99c07132677310db74]) (by decide+kernel)
def stopd7_72:=stops 40 [0x3232d36f053b022249b5bafcc48c64dbc230033ff8c34dbc14ec088926f7f8121227f040d563f7d4248e5708c9fd00067e1694de6957a00448fb7b954394c39447f11ca04553f7ef0579247278fe09d4078a7e0a924b7b93409038d1c963f92a0fd]
set_option maxHeartbeats 0 in
theorem stopl7_72:stopL7 stopd7_72:=stopg7 (stoph 306 3025 [0xbe1dcc3c60a0ff8470c1ec05f060d08183b8bdfc9c0c599935a5d09add3277098398c9cc5eee971d04c1bc5ee640b9728e6b0c9bd2e51c511a060d60568c9ad2e1c545698338bdbc257eba9c0c03f18e244b359c7244e392231c911928e210a7245389092b05c8041e1041085c8a5620820b013063482b1c0286080117047243,0x3e329b47880e18994b8ca4cbdeff86624e30ef19478de698459b5438220fbdfff4ca2c61263287194180ecc106246f4e6dea1c71dc08b6a7504038952a20960e61d3d06296f41732f97009f9998f3875cc51c0fbccbe4cffcc40c17c78327f0330cc9edcd581cbe2d1e62a60fcc061d197ff998a783dff1f44115d56a1d38228,0x19438c23c5f4632670730e1c4c24c65062f9f065]) (by decide+kernel)
def stopd7_73:=stops 40 [0x6c0ff67efbd10cfc1f6af5f3e00233fa486092eed03fd7f7fd109fef0465f81379a08cbda26f34119fb45fc29e93977083a7f7d7846de01132f72ca0d166dfc101169f825bc1428a93bbebc236f7d7806050580bf6043d4081ee48fef]
set_option maxHeartbeats 0 in
theorem stopl7_73:stopL7 stopd7_73:=stopg7 (stoph 523 3049 [0x3fcccb6cbfc638192235c040440db10db01f702159471987200df846392233039e8604c6118e4891a560b9005ac29e652e8cf4390cadcbfccb5c65a6132cf195b97a32bfc0e265960cadccccb1c63ee32c319498cafc7a1995da44cadccc332b318f980e1957832ab0c994fbde4644398724327f06654e329b46bdc0e654619,0xa625630f707f34c26c600d1c7b023580aed5abfaa65be431c42ff5665be326f19238c81c44b56268630e3fda612e2206823380add5ebfea65be5fe265e632ef07ed8ab432065d65fe64fe66634e901af1cd07ed821147243568c9ec63fe40862ae310708118d26fa80ef835822fb85410e79c40824265cee665c64f32df33911,0xc70a80a58358665e402ce2ff4655e8cd61a3253190b9d2ffb1995b954cc9c66460473016197f8812ad6a57ed4cc7c2ff0caac649e321308ea315b17cc34c7e34c27c273998d9198b8cc4c5ff6ab5330f19858cc1d5e66065fe811bc057ee35009dc65fe1472ad78a715865ae4213ccb5c65ae5fe19258c83c65f632f7110d585,0x5f75331f195d85fe64b6321f0284c59c5f30d72973e5a614e74e7335b2335719a98c05d4ea669e334b19a3abccd0cbfc11ec058edd5009fc667e67ae6fad788471270ccec6b8804c28c71c418059583332b72ff6fe0adf31637aac4665e0cc7c600e1333709ae2666604228e1801838c5fe19598c86c2d5a0c57c9f1023b8bff,0x33986d9199785fe657e0cdcc61660cdbc0664be322319b58e62e980b8cd9dbebae66c60cd7c023f80b2cbfc34e2a751a5]) (by decide+kernel)
def stopd7_74:=stops 40 [0x27e085dab7b9ac39a4fee671fb9947f08800bf22498351cc61fc00f5d9f9124a23984397c7f009f94271aee60d1fc2ca496f72e8fe009fbebd633f0b9b2f161b061e499d9a150582111fbf7ac2482c11fdfbc23a491cb63f8427f498fb730cfe23241257601222bf]
set_option maxHeartbeats 0 in
theorem stopl7_74:stopL7 stopd7_74:=stopg7 (stoph 329 3293 [0x2068b49d52d54d56d5009470d36889a8d014e013585a38854e082438d568a834072c210618ac975d517f8a3d6b54149ba41353e52b4f71048301678d46a64d53da029656db5e0506970ce658b5d96964d74d5680a582386504209acd006aca310621e68b7cd75b51d0836db299a9da6966d4235da99b75c23890946330e4d71,0x420a426dc5b09af0884437128e0884ff503b14f4e24251462b7b68765b02cb12db960eed8470581631020949104704907651c10cd268847043148e20c102671ae2b2abfc23842342388b544f5695a399a6d13cca2baa9c215a9c56213d6382aaabea9c9215a9c566b924a7054556d441e52b2084aa9e97fa08e106d4e2b4f5ad,0x1381376104d98]) (by decide+kernel)
def stopd7_75:=stops 40 [0x2a02b56f7418fe1694de6957a0040ad3edee810e7f1fc22a9f82bc15ab7b9f47f04ea7e0a9056adee7b1fe802b57d73c8fef7e117f79f009fb9dd102fe511b06fd5f73a83d89fdce61f8047d00ac57f7ee9131fc562515f7388fe110027e6901085d6f737838c87368fe2ed08bf]
set_option maxHeartbeats 0 in
theorem stopl7_75:stopL7 stopd7_75:=stopg7 (stoph 298 623 [0xe183ce8cebc9e0675608e20e3064746304314621033ab463a906be69008b37011560893bf61893b9b9d33482be831f4238bd8c418324b18c4ea8cd67bfd56285a2de1bf38ab3d179e9c96231884599e33fa93a2cdc119caf23e6b4e086b1c0c5292e8674e4e096cce8c390652c8618889d1667c6086c418673e25d00cd646810,0x21200c2388406023b7538e8676649d8471d04afd7632581bab12cff586e71c118e0c62108e0c608ec410630dc4e381c620d03a9]) (by decide+kernel)
def stopd7_76:=stops 40 [0x47f8c44e27b088f7e010d2fe591f7c107551d1a3f8754e2f6e8b0fcd1fe68704afba247f009f9640424543ff8fe51061ee245388f6b015acbc9ca111fac056ade4e51fc23a0ad5bdd0e1fcd0465ed0b7bebc236f00cbc17ec087b3232d31231902b58e8504ef]
set_option maxHeartbeats 0 in
theorem stopl7_76:stopL7 stopd7_76:=stopg7 (stoph 263 3309 [0xc8fb76c5a723c3a76c403c7821dc65bc647db8bfa08942858c65fff43fa243b1100a91cc129154a2971978cd7cd270ca1ae32405cc624ec35c8ee632435cb4735a7a20a0ac08a0a784ab28e2159054e22282104ab4e0a713c238a5c51a278882aff055b0d029e324a1d8ce75e836c31091d956d4a390e72d7cb62bf30f6e29b7,0x1ee25724c78ad4a23ce32dc18a988210d8a2914dba16088f900770b08fb651]) (by decide+kernel)
def stopd7_77:=stops 40 [0x8f10cf4c1e011f985de21f608f10be983c1a2ff3977162af7c13f54bb860d3d8460004afdb023c14edec10e091fc01467e13b047af6e931fc1e29f85d411ebdba443f8067e08636fb0bf86a4bd8463eec030d30137b7dd839dbd824c11ecedd1e717b4008fe010d17e3112cff]
set_option maxHeartbeats 0 in
theorem stopl7_77:stopL7 stopd7_77:=stopg7 (stoph 307 3332 [0xb711ceded81512a9cfd5fc4a89d4e7ea631c4203c7c7f30e3e8938b42950284eb2e6323ce61bcb23c48046d88208e0b2dd460b2dca540dd168ad5732f3625cdd2d54edb0589cc156e1aea5327993aa116e85cdba148f42d586e63f987d48b566b422dd0b568a382cb728e47dba1028e6842517b87b8c708a9c5ee128162f747b,0x25892882952f8ce5c4275feeb5d5bea5d10510e8b5c10c62169f8c151e2b1c92882752fc6213af8c40851e0ce8abfc1478a471c1608e68b6085188197b728e0b]) (by decide+kernel)
def stopd7_78:=stops 40 [0x145480bfca075af62d10ea11fc223df804348083028e9f0e9d1fee22042890177941815edd367f04983f34b983d94075a0604e21703053d8447bf009790d2224048510621e086a3a643a5c3a543fd261836e0011f10fbb]
set_option maxHeartbeats 0 in
theorem stopl7_78:stopL7 stopd7_78:=stopg7 (stoph 287 3327 [0x30d8832d82a30dcb70f65ebb6068ee2dc46bb7041f876f196e0b05c4148f2056c1468e6346f01a358522c13a648e5b010d19c191344d18c9c345f5b88268b6c8da68ae2d8836d11e08acf8521c68a60f6c0435a344f5bf3eb135f3ab699a2da67d64786c443b1b60685e8c44cb4e37f0d0ac084b929f100b3adf279832e84b5c,0xf6694636693eb734932b6eedd01ed9a4784d26c692e1463304f66926161a4796bcf28e0b0b78c0c2dc4d728e1a458334875b831819a3d8d669060305d9aeda8c0d0a1ddb8c703378c4019a3f91a3d849c161db8b58a1d0]) (by decide+kernel)
def stopd7_79:=stops 40 [0x33f0431b7d85c8ea90082afe3414183ae4fdd4e1fc01e67fe93f825de7a02e3eeeea505c103475187fbcc34c18a947971f1c5c3254f6013f0429f406b81548fe3d9009f939c1110f641209ceb93fbdf845fdefc027c434bfa247ef0440ebb8ff]
set_option maxHeartbeats 0 in
theorem stopl7_79:stopL7 stopd7_79:=stopg7 (stoph 271 3369 [0xe0b0b70b628765b9179db5245e76ccb6c64cb6c4927d429305c51472d860231cb618c681077fce5b04a73405229ee08810917ba10c848c609ee2d3886605436d1b0efe4b6207d07315948d8a0e6c2d897a81a5eedc62cdb0528886edc6296ca9a60c818416dd31736e282dc78472459472dc371e247c890b6e5b8f041f725b8f,0x52d8db94e08a3108416e09165d545b10e3058602d460b2dc0a2515b4329c1e76c9e76d2b18]) (by decide+kernel)
def stopd7_80:=stops 40 [0x20e9fc23002267e0db5ff82022d3f04bf8285152e5ddd663f8e9d02ceb93f75887f08c00cfc14ec088826f6917f7efa8bf8a5d72deeaf1fc5f28fbf193fa000b8f9fbab43aac3f8004ab1f11ca04553f7ef057afe2b35cb7a0147f04ea03c51f8080c7c1c67faea0fd]
set_option maxHeartbeats 0 in
theorem stopl7_80:stopL7 stopd7_80:=stopg7 (stoph 278 3367 [0x110c50b40319df82c41041602adc60fbcc5fed890c8710e66a3eb61c123c56a1c18c5620d46ce86ac941db744301620b68342c063108172ea5d2d632535174b96c1a2c63a9c41f96ea32d820970d44c20882da011105b7404416dd018c56dd108e0a16804d44c0220b6804160318ac1626a0612935c397350f16c4d43c089743,0x124c56a8b636d0084739db4e0882d886220b68046da8c1105b7404560b1411c]) (by decide+kernel)
def stopd7_81:=stops 40 [0x2e6cfc586c187ae676689088fd620475723aec7f08484c084b3fa4c7db9867f11921733b09193f7de8867e0fb57af9f00119fc25fe92185ddff4427fbc119fe05c8eb90120a7f01f19f880d024e9fc31a0171f3f75b87f34119fb45fc29e93972eeeb57f]
set_option maxHeartbeats 0 in
theorem stopl7_81:stopL7 stopd7_81:=stopg7 (stoph 344 3350 [0x8e7ae81efda396e20a0d2eccd5f7f19ae95fa026a66e7d708e5b041a5b906afbf113e201168127c49acd4cc6a46efc117b9a59999c8d829a690637cbfdff39a978d4ad5e6a4e0126c05a6900a2c03ced9dfa7042382c2de516c559a9193831836c1b611edfd59ced9dfa70441a57906afbf469fe1008b4092e24d62048d6b0b7,0x10724c812ac4a3bf0c43159ab190206abe355b4ba34cb3338da9f23fb0e47bbf04a7016da6bc0a4d2e1ab70434d22ce8470d53c21a63998677e6b885212114609c6d825a23bfb7421aab835532406a9e0efedcd4cc6a9625d0203df9a618e56c14d34873a5f23f71aa3835431a9fabcd4edae6a6e23f70e458128c05ae9028f0,0x5b4acd34c31c14ac35675b836d2b4e37f5673b65b420839ab76d009ab18d52c5b2da14e24699e]) (by decide+kernel)
def stopd7_82:=stops 40 [0x224041214ee11f41a6a3f94018f94b51fbff27f9408a1f5f1b88fe11f41a6a250067efdff93fa254a04dbc1ea317740481218584c83fe50c0929f3d847d12801e3e7e2a7095e93ffe44a04dbc1ea23c51bbb04f6019da2602048b01ae5282f69ec2cabf8022c5c10fbf]
set_option maxHeartbeats 0 in
theorem stopl7_82:stopL7 stopd7_82:=stopg7 (stoph 369 3418 [0x435da22efaee49d72e8fb4dd9a6dd65f20bab034f48a03de728470957d82b00a8ca8582d15dd2832b5c64174b20cea5ff92758895ca5e0ca3d2424a12616ffa6ce63c8a5ec51947a4848e54e3bf7ef4ddca632331224bfea40117047054a39894239eea4f7198f02fb8820679fba0dcfbdb518319df820b6cc33bf16feace76c,0x48ab6311e923a1f26310ceefa228d455a01cbe314b01ef7b0f51ef109688d4477a4350528b49704a04aa1fa9c46e1225ff9672b451544072b65dffd6ecbd1d43945b208ea8949c941a19150a2565f43dc62944e8f14158158ae5768a794191de4a2fa70b4bff7fcd720ebb14d316252f229b6d19244217d16032b5fa9c76]) (by decide+kernel)
def stopd7_83:=stops 40 [0xbfde47ef348917448a97e121a3429dfc9fdefc23ebffe44b78c3402967fca058a7b7bf08fafe34d47ef9f940011f5f7010dcd1687fca040cb3e7b088f6e012f21a4448090c2282435dc027e081ea9fc223db804bc868242f7]
set_option maxHeartbeats 0 in
theorem stopl7_83:stopL7 stopd7_83:=stopg7 (stoph 450 3189 [0xcc06cdef74e20d9adefb820d99de81b31bdfd0dd7b89e9b2f8581b80a2dff777e8736571b27a3359b2d8766cae4e20d68de86afe8ccf36532766c9e106bbef433c11afb8d69c94b974e1af58d7cc6b3e042328b466b24f59cd88deba6c960d91d206c861dfae31c821a06c7e4e1b1d9d25d41b1bbd036337ba0d8bde81b15a5d,0x241c36d33304db3c6d960da9c3e9b11874db1c6d8635fb1ad78d75c6d3e36bf18fba4da6ca0b4daecbf9b5b95ff4e9b598d5ccbf9b578c7cc6d56f40c7bd18a4e0b0e6d4e131eb078f421ecda8c6d3e8c4ecca0dacbc1369b479b4b9656d870f6dff4da4c6d1e46d1636876b8066d06367f4b9b2d8d94c11c41b3d9d9b3b80d9,0xef1b758db9c6b6e359b718447a847756a9c42d66c1e3597fd1b05907fd52fd86db6007bc1f41ef18ac3dfdbfeec3fee27a4b11b6f836d717fc3fe88cecc04d81d7fc3589abb97a63f60bfea0b43fec36df2735ba21b6d958cc0db5c5ff365f1b13a31062003de136031ad983d88736b77a1ee6d6e11e87ba73d35ff06bb636a3,0x10dc4c3ee0a15dff0dc3c6e16370727106e06f7dd06dfef40dbec06deef7f7036f31b758f70f7036]) (by decide+kernel)
def stopd7_84:=stops 40 [0x526814d060a7f48ca3afc23e9fa464fe1c70d04ad109810967f498619bc45772842bd0011f4fc2561097f30bbc43ee5084fb7823e9fbaf4301ff2877a9ecd047d3f23d8345fe71ef2858a9ec2200296a0223d780448ba24550486829d5bc2200fcbf]
set_option maxHeartbeats 0 in
theorem stopl7_84:stopL7 stopd7_84:=stopg7 (stoph 530 3525 [0x1ab4eaaeb41040aa54102fa0254e7b82bcd581a319ea448acbc9ee282b1ab52aaf349fe0c8226b8d598c47ea86a4f365d5e68810551d4113c17a90902108e7a84cf539792d144f5c6389848484fba7104abefb8209d7d09029509f791da5ad1295ea297344b2afffb82a3b6a9b1ea059db590f444fdfd4d270ab5eb32bc513d7,0x2d5e564d6d5507387b864890332554b51e566456cd42fac4d972bc927dc5ebaa81407bc025022819441ee11c1225a6bc60a04431c4ae65410bde5156455d11158320caaeeed42280485515539acb89f57db22518242a8aa39ac7ad5aa8cf7190411f706642a8aa39ac7ad5a85f57da6b95e9a00be8c73dd383ee0927b8a0a91f,0x112083f3c7826e586b2b5f42539ee7a13ac67b80890fa13ee9cf5676a8c572fd5a1b5d3450a33de55c8a5d78c7b5028948a653d5282ced629af18cd3d68d65d3bc41f7d794957b599574cac549aa0224f544a4abdaccaba08c8a0664ea9aaf6a01829f51df2f3ab72a12240cc9d53553daccb89f16369ee02ce52adf420cc955]) (by decide+kernel)
def stopd7_85:=stops 40 [0x3df824c10e8fe0cf149b7b30a9c4fef7e093149a7f073a46d0111efc021a40414d440987648fe15343c14d5ddd8e3f839d012614d40447bf009790d2224048510621e5fc1227d8305d8a86170761a08dc818258f47608fef7e0e75fc1269f821c182ff]
set_option maxHeartbeats 0 in
theorem stopl7_85:stopL7 stopd7_85:=stopg7 (stoph 383 1101 [0x702632372380f09bf584e02dcf3f873c79b3807078c175e8a4d8e00c3ce21ffa9bce1ad1b96226ffe1de7d6839cdfedad11e9c37f70213f86fe6362b37ef1bf588f4cd01d0eb0d8f3c79b37db07e7f31a6d479ceb59b25a1dc609bf38df8c0add582c106319c9ad23628df7c5b9b158a33cd68c710911ea51b105c8fe71794d,0x4e0dc2709638331c23830725c7086383f3b6d1d96cb8c46b383b0892c1f66b9718705e35fb38370883a0b33c2388f43374e4b761c19bdf61c179bf86f13b0debcf4e23710cd69e381fa735cbf44816211c14a32054af69a28e0ac704e8cb738230a4f9d968a3065d96a5f7b444e07dcf6e6ce06d188fbda647637ef4788e05c2,0x1c35846753ffd1719247a163ce19c9c9fe1c318e17c7304e14c6fb60387d0ce1c2d80e15de8b0d81c29a3e63067fa384f1b4e4b750470d8473d84b1f448]) (by decide+kernel)
def stopd7_86:=stops 40 [0x8529dc19e0e7387cedd9e3fa075036e889012144188788126013f0db8ff790d27e89010ff049b7e1b72fe699f833ce2bb049839d0f7e117f7bf009f10d23b351d96971028a9017f1887810eb7986c1864046e9fc19e71bdbdf839c10eff]
set_option maxHeartbeats 0 in
theorem stopl7_86:stopL7 stopd7_86:=stopg7 (stoph 446 3611 [0xc54d3a282327bc7c95342966b8a9f948d5554a5457f49c62e7e8e4d9314a708a989d444fc9a1204191721c63820c8b0f1e15a895a9161d5af69c7ab8f9529059291b1e8dc87572cddc05434b10b9d633e8cc5722c37ae4644204667b976b5e7a699888581e3e3ce70d874c8a959e88408322c04a08a788f113b2b10810645c9b,0xc3719247fa982a59e7fc7a12a1435a7173f4727c295e115b4877fbd042c412444fa2d9a3d248f94e20deb0119a32cc7848836133fc9052b163d02262227d8f144fa133fd484ff51e6d4a727fa5691956558d67fb0a8a568ca96d59d427f8a5694ff615104d4a45ba71212453fc956208e1bf5587b08e7314ab08ab905411437b,0x85627d011b907aa022d1a6a6b04e3110ea2aedfd12041052a09d7d8f0854122b163ca57d9fe984a0457d2ce7a2]) (by decide+kernel)
def stopd7_87:=stops 40 [0x6828307389fbb4c3f803ccffd27f04bbcf406ee10338861d0ed10fe118019d82048b01ae817b4297a048d3d845033c033b7ebd4844a0678260c4d10368bcc34c18c3d99844d40a8a112ce27b048512020c404093f1ddb08520e756e70776f7]
set_option maxHeartbeats 0 in
theorem stopl7_87:stopL7 stopd7_87:=stopg7 (stoph 387 3612 [0xcdb8e6cc20e735e0e6ac83e734e68e6b09d61c898b73997027034e68c732604e1689c4d0399f09c6d0399b02732e39934620c46383ec62398720d72d9afea3079fa39460458c731e0f03025671c419ad392dd970d81cc58d74730e28e274d71832c46381a30d4048644a11d45688d088046e390b2b4f8b11256bf5a710811283,0xeb203c40427f96fa2d9cf383010c269cf180e7bc0839e36b0139eb1cf39479cf1b5c622a9b519ac0ce77d188e6ac3aedc5ce77d6ce76c73860519aead3873ae39bf1cd3a327f85b873b60e75c201a31ce9ad9ce78638841cc18e46c0739639c72b05ce70c737e100d18e6dd6ce6bc737639ab02b1d672fe391712e5b605628b9,0x25c621460b9621460b0c4031a8f4273f639f75be68e7cc7a7136749d4e7ec3cd1ca7afff3667296f6ff9794a9cfbb9a5e9c4b9d2f5a31871261486b9e2273e61081198ace67c08b0d686a04ae960ec0c1681cf7839]) (by decide+kernel)
def stopd7_88:=stops 40 [0xffa213fde08cff020904e2208c3f80f8cfc40681274fe18d0070f9fa0843f9a08cfda2fe14f49cbb841ce234349406da7f0f2a81032dbda4388186824fefdf517f14b9c5bddb63fbefc64fe8001c3e7eed90ed70fe02031f071aff413e8067e08636fb08105388ed57f]
set_option maxHeartbeats 0 in
theorem stopl7_88:stopL7 stopd7_88:=stopg7 (stoph 388 3583 [0x60684138b712ce2cce8cb10a3058c62b1020e2cca5c6210ac16cbc60b52e26bb09a740e1d13f2e1dbb0daec627c107503188362d0220f6a59cfb81b11a6bcb9d01838af79a86908e2adeaae89d01863962b4e62c0838a73a19cffada4714638373a2730e39577ea89cffb98e9ca988b6810d8404e27c48ee78ab08e2406d3a6b,0xf0db14e0a71096c3a1b02203a1b11e2b13d3a172f79feb9b479a392b7ba710810717e41ab9fe73464049e41c938045a24d6042640a40b5e2742e0385b086310b8c49c3f1ab935593c1a7fc9d09815cff385b1cc1396b481c3f1fcc3e5cb5b16db403263a0f00326e6731e395b481f0ebd1706a0f9d0790ae3107fc1074167435,0x743e9fe20ff6ae6db1dba5b50727e41c61998270763bf1e73a2b1d1395797c05fc328be2ac4f4e88cbde7fae6d1e68e4bdee81016bc4e88d3fc4242859247ab3a1]) (by decide+kernel)
def stopd7_89:=stops 40 [0x103e088889a093f8447bf00bfde47ef34bfa247ef0483082a2ee1476f8fe013f0444b476e8fe44b288eeb1817367e53151c14fb3b0958447eb0bfc2604259fd263edcc33f88c90cedf7a219f83ece33d0e38bf00118fc25fe921838f7]
set_option maxHeartbeats 0 in
theorem stopl7_89:stopL7 stopd7_89:=stopg7 (stoph 449 3591 [0xa5f1d2d9209fe20e36c80e11d6e8e95c4ba3dc0ff6ae4db1dba6343a2f4ff0e35c0e9c218efd1d29b9ce93c74963a475797c4729c02fe1912f890b5c5033fe32dc41c69901c1f841021d218e8fc747603a37025e9d1985c9a1d17a7fc62b27fa0e33c29cf45624728e38cb28c14e21020e31c8310ac4fa023320e50c022d126b,0x8b203c538838ff333a87080f56075063a7f1ae74f6052b10138f71ee84e9dc74aeb68e8fc71e6121b61c75813a3b1c7782387fb50e57a7f812984f821c7384324972f2c0e9dc8e9cc74de3dc0ff6ae2d11cab081199d3a6b0746e9fe1c71999df935e9f970edd8cdd2db1a13e70967410811d33810e8cd3fc38df08629074c63,0xa23d7b9ccdbdc4268b43dc406df3dceadc6b827566106755e13dc3aab20409d5383aa301ccb83a9f7b87536039937bfb8752e0315ee73dfe1fb6bdf7f81c10c50adfe8135fb8c70318e216b58e072e9c104208e0a7052b48e41c71fe4f13a830ab38fb0272060e9fc0b5c0e77d6cea4c751e0b16ab03a7b01cf783a]) (by decide+kernel)
def stopd7_90:=stops 40 [0xd17f9d997777387f08c00899f852d7f058a7b7cf802cd7f827ea9770b3a3f066b5f08cfdf3efdf00099fda5fde02053b3d8063e08a35f09daf60f147ed8031f054a7f6c0997c033f44c0431b7d82cd911dca1fc01e67fe93f825de78a37761997b7718fe44d00bf]
set_option maxHeartbeats 0 in
theorem stopl7_90:stopL7 stopd7_90:=stopg7 (stoph 217 3758 [0xf8080f38ac666ff0c649b71d148bf914314ed8894368e5b8a6f1cb7146fff768e5b8a5fc5cd3c5fd3b7fd4e4b85a2a9654a9c608eaffbfd26bfafed3d109203181e8468cf30e88b58b2e08ca3bc3728617a73aa68825f7100c6014975c9a03203220504a08c8a7064053820144a454248849128898a724638251c42138e730f7,0xf74558d031982a8efe5c47508e0808b]) (by decide+kernel)
def stopd7_91:=stops 40 [0xc54019f61042d40919e44138033fd27fd423c0977833d827b543dc33a119fbbe51dee090907f867462ef0491d477a8779802345a3bc43bbc7f6c68b4ee09120441f4776877580594bfc2604259fd261866f115de610cf41ae011fc25fcc2ef117b10bee0cc8ee97f]
set_option maxHeartbeats 0 in
theorem stopl7_91:stopL7 stopd7_91:=stopg7 (stoph 328 3751 [0x8257421080a7043b071d9d8ecdc90208ec0c31875fe42080344b8dfcec8c75f63b3b09f0059d2e77fee756e402ce8c3af74bb4735c04012c763e3af31d9b82f9df8755e672e20eccc765eaff7678c3aef04ba704666b87b880a7123b171d7593ea5c35875564e6b8470417b9d898eb9c5f3bf244d70ecac764eaff74a418c1,0x770e1d48d876f65cc477063d3b7f235a03b7716cedbc1dad8ed5c23d476de476c68c56076f63b77076e6476de476d636096c3b6b1db38ed6d18ac3b5301db18ed7c76b63b4f733b5701da9866769ef622d87696362b058847040ecfc1e311e88c70ed1c0a06313a8d69c0e30d81da19d00dd08e21080798b7b7d0f723ff23b3f,0x3b9f247736d6083b977aecee4c771e0ee2c]) (by decide+kernel)
def stopd7_92:=stops 40 [0x33d52eeeff1fc14ba937848d3f845033c033f7efd4091c043294701045d3fba067820539f3d804fcb202189a02469fc19e019f8efd1fbf52fe31328bbbbf413a401a27f833c276bdbbec7f1df93f7b6d4806782a5042d4091a7f0678067efdfa93fa25033c10c3ede82b7f]
set_option maxHeartbeats 0 in
theorem stopl7_92:stopL7 stopd7_92:=stopg7 (stoph 315 3816 [0x590e9a625683cab910a4ab65c1aa6829c2f59735828462b19ad7b6d8a0144a8500daa6b965388dc908e268556ce204acfd84bd6a524639ac105ed4b1a5680b9764bb69a6ad46210b196e096c11b82ff24908e5b896d096444b2ee6ca2865dba20a94efc6ca3b6f5825d6e8e5253228ac57f925b7ec12d63aee44c0a4514fbf5d,0x267e3b4d396ede9c18c46b0b74ce22ff03e7b0b70296c0e79653c4ac582ab3d1115cadeb57f9e2ca6a41676d27ac87b0a16d170a1d9b17db61eca9db415675433b303e36cd607b6865b4688cecc3f36cfd59543584f364a9879b6c]) (by decide+kernel)
def stopd7_93:=stops 40 [0x219da187c3c147f14f97e123419a3c0c022e4123274a17d47f79f0918447e0cf888ec22001dfa022004bc23284f34217a045d062a81ed5bc2200d49fb41194279a10bd022e5a862a8d07b75202469fc19e119fea44b793ac7f06782c53dbf7ea2c8f017f]
set_option maxHeartbeats 0 in
theorem stopl7_93:stopL7 stopd7_93:=stopg7 (stoph 442 3860 [0x48f23c1f3c5f314f22d851210f22dea039e4399d9c65b7287c4f20d853c835b12953c7f2d61e3d91e878ee1dc1463885acf66b03c7316d0703c671e3983c6f1e3581567a78de1f5d950d0f81cb687d878c6107c0f1ac221ed88c66b4aaa152d107f99e3380f18c0ad07cf17c2ff101e3113eedc3c5b0881c19046611c0e6b0b7,0x36c2ff101c41e6bbddba67117f81f0f32dec2dcf34c799e3cc709e6581661f3cc75b3caf1e4d83d851b4a54f30c797e3cbb073cb71e598f2bc2b4bfc41e55ad87b3ca716c3ca31e4f8f26c11c5642afb3c6f5b529e4b870a533404b6c50f24deb82d05354bea78f6453b6316b9e4b8f24d36fcaa6af2a53b446741f0a1f1b66b,0x79de2da0e78ce19880e96bb73ceb382db61f45634392a9e799c269acf54110ec2396e79deb679d627da78e60ca261427da16cefdc36eb9cc42a710b46b889b149e9c315b6a335e30f39d6cf34c5034d741e7183ccf2335b623cb71e539142d8c5ffae79ce3ce31e6dad9e638f2cc793e289a1f059873cc75b3d878c63cdf07cf,0x52cc79ee3d1cbb467ba059fa9eadea1ac0fea07620719ae]) (by decide+kernel)
def stopd7_94:=stops 40 [0x113f44bf9627df06b8247898fe511b035d5f78880c43c7f835e22f64f10fe0d7040913ebe39d1fc3d2095f7878fe515f1841e93c883701cea7f0f4820489f2f844009f9620bd8241c581c38fe310f05ed6f786841a83c2c1229fc027e08a5e8f090f071fc017e33b44ff]
set_option maxHeartbeats 0 in
theorem stopl7_94:stopL7 stopd7_94:=stopg7 (stoph 373 3902 [0x782552ebe7eb1452ec22ee25c48763e88588a6efbac491914c3583228c408b9a30507b8c18d028994cb68204be8a5ccc68a53dc0b8c9392e0b8ff43dcda6f4b412bc81f71719247c91e7397325a224f702df209716088f978cd683628c52e51cd64889f459efcc3dc10c703f70d618622ec16b5efad13ebb119f28e7bc79bf70,0x1442885ea1bcd101f1a191287dbee21050a1f6c862bf938d10ce9c668caa5d6bfb95fc6a62c51cbb0a61845fc096602e74932d8c47bbf2d420f3a66813dc310e30588171820c62978c167532e9de7ad9c4939932fad03209ae08484b809221022500f35ffdf7dd020284aa50d60a7052fc22f6911737a33c]) (by decide+kernel)
def stopd7_95:=stops 40 [0x11372c809123e8f27427aaee5901075d123e09ea3f9446c41d7189dde4a844119f836c12288391fd5024577791879087f08c00cfc14ec088826f69012281c390278fa34621204f1d478d878c87f00cfc10c6df601228f170f49fcf020489f6f78a8fe0d7089f]
set_option maxHeartbeats 0 in
theorem stopl7_95:stopL7 stopd7_95:=stopg7 (stoph 275 3921 [0x769c10e61eb391ebd8f4e7eeae7af609758e24e7b91f196f3d631e82c4499883dd062020b01e724aa7ae63d7e1a1f984cb7d0f747abe3d7709ccf56dee096e3997a870f78fe68f5ddee0fbee7ae610cc13d974e7b9eb797bcd5c8d875bee7ad60f2c160c6297054bbb30597e61ee3efeeb1e73250f7e7345974e2f715c673f79,0x5b0f62c9c4201107b1ed76e7b168cb67b0e10d6072bf8c7637e5b4efd87b0e10cc176dbb0519acf60c8123d7f20d657f18edbf87b06119bbebb8cafe31d8237e5b1dc66b0f5fd182edb]) (by decide+kernel)
def stopd7_96:=stops 40 [0xd10f3b3fbce43f3469a40548fe68d04afbcdc7f088013f04316fb0320fe013f043dd4fe013f2c8083569fd509257779a87f1248457e092428d248c1201a22494799802a44928f310fe0849230fb7a0ec011a251e5e1e5a1e561e523f844fc113dd6f4908fe11372c808862f7]
set_option maxHeartbeats 0 in
theorem stopl7_96:stopL7 stopd7_96:=stopg7 (stoph 320 3940 [0xa2ccf08e4b9c7046382992e4330c7a397e91002c644a25bb04901c197e94bff8ecd651c9563975dba108410e5d76e854f056c582ab625690712d84b76bdea31124b56917bb40a0b69597d164a0524174645edb1080444ebb74a3107e5bf45621ac0fe890ec402c62561211cb6a541c15607258254e2100a0532ede419cb45e07,0x2388f43374084711ba0c17e822521dfa210208b371df4dc4837053c0a2465f7da719c4a00b19d485108b980b193527ff427412f11e7ffe4d61b487573015f7b91113]) (by decide+kernel)
def stopd7_97:=stops 40 [0x3d0d047a41037a0a3cfc3f98040b372c893f88c90cedf7a219f83ec033d300815dcb223fc45ec42fad17f9cbbf04fd52ee09b4fe11800133f6d68102ddf2202a4120102911e7a3f8f04027e1691fcd27e588782093f8447bf008697f2c8fbe08332ff]
set_option maxHeartbeats 0 in
theorem stopl7_97:stopL7 stopd7_97:=stopg7 (stoph 298 3960 [0x228a5f8c524d78994ff8ec518ec238e8613d60ad79e5a7258b37487629e80b2530befd40968ba5215f53117e7e6e2ef3fc2eb2fcfcbf5bb2c7d109e714a87076840821b09741d58e0a77eba09d0918e2751ec1d11ed294018f082bd92d3164f7c8e619309e30a3141431cbf02e4a38ee59471d84b9667e178b11ba667e0cb43b,0x15c01a72cf8fe7caaf8e789f8c719c82a7c7792e13de0ad6bdd4299d98ef52e062a04fd9d8c10d0213ee0b5497108e224b6d382514be4b8a49af7504f982b54e84f782d5af08e224a211c8d0ef4ed3f11c42101c6]) (by decide+kernel)
def stopd7_98:=stops 40 [0x1446c3c54f6f761101fabd804ecd2025aee23f9a05edfcca2365ee02e628340f7a088d7b7f905eaf616d5e422004fcd2025bee22042890182ee1ef3fbfd05e8fe110027e096fb88810a240081aeef457f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_98:stopL7 stopd7_98:=stopg7 (stoph 664 3976 [0x731923251c427e310bae31582c37a979c03b8e3144dfe228c11071a1254e7e4535218ca0c369ced13f3655f60133e93f46b426c01c3094710a7e00e188d0a7814108dbc4736c0225a2e141a1c08e6b801632b82113666572c96cb2983418967ff01a7084a25849249284f85bd38c4237152a6de0089847a3b6f57123e6e218c,0x202260117052a86a3ce40f169229fb4e41423536099bfc9f288a304418092dfc66492eb424bfe98022e92d8656a24a9cfa69314c31313f37ceb41599f13f35a0c070c2294c000f09f99e2b33fce9f9ac0c070c20428d6024a9574c087c9931921b809200e18d89c71ca2d1c41830535c4948598e2b0528267b6530d4a331c628,0x70be52753754c476a82a92afeb289e1c0920b873dc984ff80d455ad45333504081cf324f55d569510d4808b8045c8c2a97534e30b54d5504826073bc91554d57d4d60e849232008ba3358803f254fbd3cfd58a168b786e72bcea6a227ec01170bcf3d8611c0117028410bcf919918cbb5ef3f0c0496ff2ea60226933f10fc446,0x4c63b1996d3bf70513b51496a29085278debcf12a2894f49ab109e654c5f293a8211c9013b50045cad3d39208a40117029e850c5505631204280c06caafea2990aa2752f5047ea84754d55551209e2c120d81cfb26357357d515a64a631]) (by decide+kernel)
def stopd7_99:=stops 40 [0x3c119b87453b85a5b39a54e7813670e8920f49fc2d29bcd2af40099bc230033734c0451b382d504e6791a549dc1a2d9c01e67e1d147dff49fcf02287dbd50fe0d15bc13a86c00f1f3fb43fbefb6f49fc15286c099bc230033734c0501b386b4f2770880078abb]
set_option maxHeartbeats 0 in
theorem stopl7_99:stopL7 stopd7_99:=stopg7 (stoph 433 4081 [0x86f2cbc5c6237f725e9cd72c0bc348e4b179f2d21d9e895da14238bebac040284532fbed8cfb08e178bcf420e9bcb3f72eebf73e8cc2385eed6575e7cb31773f2f1f5094f611c59501f30eb3af5114ca7bd7a6d6ed5b539eeabaa4ca7b05b57535221d1960950873f5755cc241f0e7f8044daea5e084fa6aaaea782536d02d70,0xc1d11ad0edd3dc631a89d09519ec238c6a3a8bd957d018f11533aabb7b39e8031e3dfefd8195566d40d6953992138741c7baba7b192fde4a69556065f629f7cb4d1ef25aa6da7dacaa7324230e81978a8950a83d45e67e3ef13e492c6a21d976089649ef917d7d9eff6325a560b005ac28b79e8bcf4e06ec02bbf0a18116d971,0x981e84f8495dd424249689428c1d133a088d729f010476e8e2a1e552ea6812b6d5e15090bc0e8782f34b29313e4bb29b0aeaa92158742c7baa9622750e]) (by decide+kernel)
def stopd7_100:=stops 40 [0x880fd5fde7c027ef4947a3a644b486354319a18c4bd18bd1a0d897a11ea3f9a08cbda16f7d784603f5b78065e0bf6043cf307ea5bdfcf91969b7850db3879580a76044580cb624502649de7823370e89770571b382cd77a8b3c63cf7]
set_option maxHeartbeats 0 in
theorem stopl7_100:stopL7 stopd7_100:=stopg7 (stoph 404 3981 [0x2cbd02ac7efe5740a720519027d2d025c7ef68c408f2045a3101dc9c1d23020d026c240834b4097270fddc06487e1d1f4880fe120359024c5e811e408b204392040832407f2035901ec23f7301921d8746def940770a039901bc280d640670212715921b81d174a1d4063202f9016c21013c9f4047201d900dc6b3f6f1f3f9d9,0x62969fcd8124430e938940271fcb903bc900bc5e903ac5e7f2604023206d874ec3b9e8681ce9681c640df7bd036c489e1d3729402f206b8044c81a6f73f40cf17a2f3f8f3b2e587ab9f9fc59032c818e196206190817e467f1848961d330089a4bcfa2d1e1f32f40bb23e83205b8bcfa1dcf7fa059902bc034e3f830e97a6be3,0x84cc2be25ac5ce3e3996411b0ea3806cc3996af8822e1ccb00d9b3d044c821e4f47b8c3fab46200584807e401f200d8ff7c1ff3fa71f4789e3c2788216410704b40131fed83f540e3206584fe8c7324470e95891040c24f40ff207d9025c80663f9f207b920038bd3c503cc5e29ebd4896801e3fd71fe99d0fd5037c818e471b,0x1053c27820a59051c20a1904fc826e412f05a1e2b0f21411b208b8281c3a097e5702eb2787fee3feb3a23a9ff9838da8bb6256ca8d101e648ae571d3f0823e1cd7020a79388296d6ecb414706b2f4143209d96b1413f209d8504dc1a89da82662f412b2097b9a095b7f8824e01b320919047c4f260731c20d2e04bb00d9]) (by decide+kernel)
def stopd7_101:=stops 40 [0x2fe0ab4fe23540cfa7e15541288c5fd08208e61fc62ee118002a6cddeae51777aa83c080440023f46924a423f2e5a7ef53011f8cfd7f7a887e80cf2bbbd3c7f005f9a3ca277005f90cca277127a3f58cbc16a63c1069e7cdc49e3f9e58b7bd347f08e9de787869dc007451f7a58fcc4e3ffa08bf]
set_option maxHeartbeats 0 in
theorem stopl7_101:stopL7 stopd7_101:=stopg7 (stoph 340 4180 [0xd3888f8318a310a47040a2258810753c299623d037053cc56308bec00a854f411cd15f631c12a7ccd74d51ef24247f581524005bd2cbd73d50eb2ab3ac6480e7a3117a8fea152bec1282205539eccf58c47aa33d9a2a1ef47a062ba6a9c76831050589687d1109ebab0aa3395e47cd691b014f0f719cc916c3a86c2a1cdb294f,0x25da9750a02be24238e82b33e4904ddc8cd6b015f02032efbad3c0a0284aef00c112c1d63047109f32ba00c797b25c8470757c9c9f78645972c581ba7828c0d12c1d5b09e0231c41a1d532258ea793c13c05381a0755c4b00b18810155f412c900fd0908e27]) (by decide+kernel)
def stopd7_102:=stops 40 [0x22004fef21a4448fde08352863d09270fe08352dbcc7a8f59449397f00cfc10c6df617f0d4913d3d98ed0c729fc113e55bc033f0431b7d85fc9f21254f68474211a7e4db4422afe1cd189f422004fd12de597f7ef04105442187f0410556f00cfc10c6df60156ff]
set_option maxHeartbeats 0 in
theorem stopl7_102:stopL7 stopd7_102:=stopg7 (stoph 310 825 [0x610eb74405071cefbad070c20df9ddbd0837642759e2836e41b306ad95bfd1d6b256e8a0d79410d141a708345c4d7506dc304b4dfd167ff75d3ffc667a0d9906bc9ce6c14d18c7506adce273ffee434355cefff1cf06de834e4274dd2e733cb76a12f75c86ba9068c2ba0cf9065ce435064c8316417f20bda5067c2d3a830e19,0x745e9cd6edb1d79eeba907ec83e60ccf7c2907dc83de0cac5c67b61d683133d737f76d9ba0efb5a0fd907dc060eeb1141f3158b907bcefbac141e33a907ac182f9070d7135079dcd078c83b641d320e59071c182d906fdffd079dcc5d41cf5b305720ddae36a75078c9c41df6b1076c09de60accf41d7083a616841cf7376839,0x18e0c6241ff1ec63a211c42073a21019d3da739ce6e8e86adbb8bbcc12f2d883fe779c433042f0c0410ec60ba2ec66b6]) (by decide+kernel)
def stopd7_103:=stops 40 [0x9a4fb1818941a163afe4fd1fbd6c3f8067e08636f7dfb02c74fe84b427ea7e0a95bd50c5dcc7e1f8220bf9457c9f63f98fd0812808afdf9e17f04dbc9f63100cd5fc223df804348597f068adf6b22ee2770fe019f8218dbdf7ec2fefbe17fc89fc1a2b7da18f7]
set_option maxHeartbeats 0 in
theorem stopl7_103:stopL7 stopd7_103:=stopg7 (stoph 305 4226 [0x76fb91dc994285c7aeb3aca63b7465d1489b2031e1481a4b565bc485befd89fbdde6e38d4c918c3ade4c284c0a9674191964834ca028505db7b2fd69e78473d97eb08e3b3ecbf584bd79f925bd8a0ee41a730099eb7802be3708e6b77df2d0a25f9fba226d174dc01136bf6eeb99685975dcfb0bdd91984bd79fc88734b7c83b,0x1208b61ea8ec850f9d10479c057d2f5a73de1e820821b80ba34542a95326817d12915d62a70f55d72ebf6a79db748a7eae567253be8bcf049113ebbf72cddc13d10bcf924b7a67aec5af3fd08e3bf40ae88c1a5bb19146088d6024508e7b7404ca143602b52d83a2d2a9e2152]) (by decide+kernel)
def stopd7_104:=stops 40 [0x8636f3488b2d1f85a462de2311fc021a4fcb1081c121eba82314fe6957881cc08636f10393fd1f923510a6bfce189ddefc2203f57f009fbef965fdf7c12fefbe517f7df6d617f69fec342bfbfd89a6c2341892fe119fbf3c1585de30342fb]
set_option maxHeartbeats 0 in
theorem stopl7_104:stopL7 stopd7_104:=stopg7 (stoph 374 4263 [0xd428dcec8ca2fcfc044cebca9943ba1b80226d7edd044b5ac239add93dba5fac4944a250857188461c0519b5a054f3a6c64d66979c28bc48ea954aeca6baa1b22c925028ace81a6ea6993cb81d67205b70b3254880af840ad62e6ea6144e7644a9e2b1f7e80f99de4ca144642802265f5760d640a2532bbe808995c84713a6b1,0xe57a8f6485e23dba282f76850144bc16732ba03afde9ba5bd3925ee81150aa54c128858c901673add04065df75fb2490740599ea582a12007cc1ecb2f1423539cb550eb58290c0aa675300f10156a5d8c549ac6a2a935536c8cde0db255cf5e30a540a3f3a56a1476914aedd4f5d69a32f3b64bb752d48b1802269326708c588,0x3a7b76328a2074dc25d4672ea24525a2f93dfecaa8470ff9271c9090b292]) (by decide+kernel)
def stopd7_105:=stops 40 [0x1f5e018141602fd810f603ddb7851d8fe7b4c0f2b014ec088b0196c48c64318d815edbc230033ff8c34c2cdbc28ecb4097b8c4880578ff040d566f34abd00266f00cfc1146de09d4078a002bf6ca04691187cde013f2c8085968f5f7f]
set_option maxHeartbeats 0 in
theorem stopl7_105:stopL7 stopd7_105:=stopg7 (stoph 263 4313 [0xca0c66ffe2149e2ff351372530f1b7397fa205d45e9c5cfd1d7b76a88f7a43c6c859cbb2cbd3d23d5f633d8dbaba1ead8d0901275f65e7aa26f6a5e2e979ac044cec4d54bf58523818bdffc3582e8fa212e8470dc1d096efbc11686a33ff40a91cafaec044a277d1667a75505a1ae8a6e8c627442388d60eb335bbea063106dd,0xc7b60a995a99ac9ede15a99233875cc9852b8156c099eba84926831ba44bd34fffc1678aea4997805525ab8549a7ffdd92f4c91cc3b0e75796c97ad92f4d37648de1d830527a5ed66d445ee53d2f16a5732f10cca2c57de31430a7fff9db2f1d7f05298]) (by decide+kernel)
def stopd7_106:=stops 40 [0x9ad03464fdf3e1180fd00cfcc2ef11241f6ffa304209ac068c3fde08cbf026f341197b44de68233f68839f4083a7f7d784603f5b78044cbdec29bc230033f3459b7bae0598e8116cfc142c5459bb826c6201c6591fc19adbdf5e1180fd0430fef]
set_option maxHeartbeats 0 in
theorem stopl7_106:stopL7 stopd7_106:=stopg7 (stoph 379 3958 [0x6ec430f2029ed082789509fc85746582f6286ee0a5f021158b60e8831f8486ee443321159d11989e86e6042185bdf60862e1143731ec1756b2f050c4c28866f684f65ad10bc29cd60226742f110bdac4a88564877e43af048d61d77052d8157c85461096c7a29fcd06cc0c7612a1fb8ffa2139108c883e43f701ff43db220da4,0x7a2ccf19a223849c43e300910d05cc079c2221829cce88442701ff442722138ff923f8762c14de056b3a0840e2bf7221b927107fede886e436f13d1829ac0ace3fe868e1080c57e6110dc9ee87b1d13d0dec90d5d18e82747d85338158c1cd06dc0c8e02c64b1221f910ec9e886e49dba7fd3d10ac9e14c68ce60c8612ba11c9,0x97dea11b9111c1ff10feccd120c09cd11fc223d844772239801e705419d48e0a1fb8ff8ad116c2083da22392237911acea2339118cea22fbd87fc43f30a1af866ea7c599ead0fbc11c4e9ac6310fac2044edb42330222d83fe87ce0be845e04affc00b19115c88a62bdd444f1ff0163053b840c9e444b271dd7ed9a1e190a121,0x3da1ff82a1c28c473741]) (by decide+kernel)
def stopd7_107:=stops 40 [0x1a444859014a8090146885f40e7afa013f44859014a80a827f0b2ade35b188f6505950fefaf58cfc2e631978c65078e40668467efdeb0620c640f1c7f7ef08e8c47b1832087fa4c30cddf77119fbeee433f7de8867e0fb0030fbd]
set_option maxHeartbeats 0 in
theorem stopl7_107:stopL7 stopd7_107:=stopg7 (stoph 469 4380 [0x3022559d0f662a1ff0a7f0cc4f914d44831ee582676bc19bcaccd42a4c045b440cd61126d2ee8a24d814bba2893605129c6aa151e044a316c231a911fce83339127c893610892e488f674b03cc53750ff85f235a7b85816016322499123c57ba89163fe02c60a8b003319121c14fe2bdd065f20df03958c01630211cd25d1201,0x8cb957cdd12cc3b854d84239ba0cfe779f5fb13a0b33d12bc152e4bd88e6ea25dbca7fca958c42513ede1ec4f44b7093a956bee3109fa52950ff40c668117df14ad59fa87512dc5bd12cc9fed12bc19412a7a3fea32b57d827896b19c8aed355090fa08e375816a8ba08215dcb78208d62f69d14a22ea768bd4444b44062067,0x4fc8a7645370845333a8a0619fb2297914ac8a4e0304523021147d2c1d451b228b9144c2450f2285845074b45030677913fc3a89be44c3227d913dc4b1a0b2279a31d11ab0028e44ef270467c234e0466c89d644e7227193a02be044df0d03844db226b9134ca5bb05133c4b44cb022639130c107e1a030a658468c897e03c1c,0x422bfa5822bd9d4577460968b9145c178915cc22b7838c456b0e88ace4e229d9158ce882f0455f0608ab625828aae4e3a184b455322a79152c8a8e102e8a31065a262f083f229b9148c8a264543228191]) (by decide+kernel)
def stopd7_108:=stops 40 [0x13f04513f844009fde4348891fbc12642071bd9d10c200e30e7a7f066af6111eec025e4348890b20295012f6013f040b94fe0cd5ec223dd804bc869112164052a0209ea7b066afa111ef40150bcfd]
set_option maxHeartbeats 0 in
theorem stopl7_108:stopL7 stopd7_108:=stopg7 (stoph 428 4448 [0x49061d8f0a67846bd2078582a7c5e9c128e4b9c704e38208d70764b2fca6bb39659642a46aa45df2e93ae31c90909741132dd44cb09764971880e4a0740f920a592e880e814cbb706538e8616f298867765a2f03821de0ed96595a8ef13ca8b54bd5d9573b4d43c124a71065a367792cb56538c74e5463921200a76741132dd,0x155e062468ef11cdd119f04725d2538ec8555a33988cd82f75324921c3b260aa70ba908bc044c2451197080a0226045e17eb9720e9831a490519e81d1d0cf7087783a365e642a3bc412350650329c63a08db82a8cef8c924238231c909106dd044f37513cc25d95cc46cc2c10bdd941b1478c64ba20bc44eb114a71d014c40ba,0x25ef122bf10630624686028e46b9619f914ca2188dbeaf600f987450a]) (by decide+kernel)
def stopd7_109:=stops 40 [0x3ec033d30bbc45ec42fb8202219c1a2ff3a02ee8650fe88233f0a5aee0b15ec1b69fc01663fc13f5501777b58026d7f0b3c04fce3602474fe119fbe7c00267eead026ee913fde5363500f81e700ba9400acaef187f0d6804fded23f9a4fcb2023fc35ad93b9408bf]
set_option maxHeartbeats 0 in
theorem stopl7_109:stopL7 stopd7_109:=stopg7 (stoph 422 4503 [0x7a535775a75013f3a26c5a851981968f9e545fc470c1576a95ed577d6c9a094a56346a1555ed6ad5ffa67b9275398559a4be4215d65e9aa156ee550e156655f3732a630522c924fa51ce714d308dfa32530e4638874108e21d01408227c1106c014ecea7109f08e3a287609d240ad2341d074f69c75a569ec4f92ec62963ec3d,0x569a657755d8c41b90c2b6d32a6ea810b8e7753543e15aedf5570ad32015f678e2a0567a7578541d028718ea7ab9a8615969f538d406fc73cb26305df7fb09b6bb4f57350c765c158e9f538d405ac73cb8c4a317a19b96fcaa82b1c8dc4238ea8abaa861586a3539d4081c73cb1d0abf0a31007d6a5bf4af5a8b60d4052753da,0x9c473a935cdf2bf7465d2d4d719c1de6b7528ab9acda80296017675401ab20dc866f85f2bf745455cd65e414ec995ee802265252b9fa12d5b5655406ec2abf52575d6cda4aa56a29aadeb2ea035e535f8ce7a57eea4d56f59750077c2abf28a27407cc56a93d5c56654067c05146cd0e447b398]) (by decide+kernel)
def stopd7_110:=stops 40 [0x8013777df8c9fd00063f345180b54139b64ee09d22840f1494a0223df804348097fb88802eabbbdcc3dc47f04ea03c4bf0ba944ee111efc021a404bfdc4401595ddede3f827501e25f8564a2eef6d0fe6203378c4fe23241bb7de808020fbf]
set_option maxHeartbeats 0 in
theorem stopl7_110:stopL7 stopd7_110:=stopg7 (stoph 379 4411 [0x7a37191b7c91b6c6e9f0596f42837141b82ade8f6082086e020b119e029c96e82ce57e3bc463722f3a5c2b7c8b4624052c57bace27c663bd2313852e8b2e08bae015d674238e85739167c480d58424627236b8314e22da46d3028afdd459b1ae6f85f2bf118cc8bc697123679165c8d9646c715eea317b5d0571894e856f89af,0x3b0f50c71de02ccf3dca3880415b402dfd1c4c08f4416c43470f081a38196b14e238585803b959ced9ccf6da8c1146200d1c1c23818058ec2382edc238947a18e2b60c60b018c8d2b05885b806210239605237f91bec5ba37b81c9c0c608238e014700a37391b6cb3c51bcc9c371096f11bbc27a8dd603f388e81c46e74b420b,0x29bf74631df72e09de33cbd69f1471b03a8e2e76b5cb1dc6813e4b3de24]) (by decide+kernel)
def stopd7_111:=stops 40 [0x7bb902a5eea86451fdefc13abfbdf83c41529fdefd102750c963f82c49b0f253dbdf82757f078824fdc045b94244fe09d603c58118019b8d5d80a9622602b8c40886f4059a184ee09d603c59b8be5481d77519bb8460067c3206c68fb7]
set_option maxHeartbeats 0 in
theorem stopl7_111:stopL7 stopd7_111:=stopg7 (stoph 404 4551 [0x2d0cc4a1dbe58293bd386596ce09330c1055bf13f2e7df32c10bc34e8211c4fa764a3de1dbc94e23de1876b2c767c051bff60c627c5e7c824e27c7633f6227c5e782c4f84725c52a1de22a4b6574275d69a7cdd53960e89f35c81e1227d084fb1bf94cc1d152d082424a2ca80ad53e3b366fc44a1081f7237e22504a96fd0b37,0x7da2f769a010586e859bfb237eec11bf913b5ecf442041c28b37f62108585771af4ca2c0dd0a5dc80ab5281bff46719c6179e8b37919a4ed5862096e31d83b48335e8686b4e2e60ed38537c23b652a0f177a9b7f2225037e9cf475036b30d6b276a8c1e7e8ed1811d71143c4c1e828474c020906123a1e899fa871d02c6808b,0x1d865]) (by decide+kernel)
def stopd7_112:=stops 40 [0x3edcc33f88c90cedf7a215fb607db3d04e8bf00118fc25fe22483edff5b084fe09d236bc10f9fa1d4302fe2154ee03e2bf6c20344398049cbf8635b003e1d0274cd8d043e7ed097d1a2ff38f76c1074fef7e35704ea7f7bf08bfbdf804f8868152ff]
set_option maxHeartbeats 0 in
theorem stopl7_112:stopL7 stopd7_112:=stopg7 (stoph 443 4585 [0xcc7dbaee41d553b7b5c55564f4e6fd262bb8c4cc46bf96fc0662d50adfbb77516b96fdc553bae43db7e20c8bcf55e30aa847d0586e8528eaee5155d82a7de81bf10f611ce629ce11e312a82396f78a9a745046475dc95342913a9aa0d7ddb3f35f46ace9a938c5cfd1dab2629c611df294471c9a1219d332f1699b8c705097bb,0xaf92fc88a9f52f8ed78d7011097c599fa95fc6b9c6fd025760dea045032b7f18248999faa040dfdbc190fd5f540491bf485ab0c054620fd632dcc6232a661fab7e57e0c6aae7af2fa1417c9951425f508760542bdbb2df8840822cde5bf4eebf6df8bb40833af3d7b94e28c7551100147620464cbe8215bf10edca9bf4276054,0xafc76512c499a43594136b2e957d3aa7c76ccdf8957eef90499a0a860df96c44e62cd0d4afd22ddbf90499886b2257e8412eb2e9bf]) (by decide+kernel)
def stopd7_113:=stops 40 [0x2f21a4447782bd256863700578bdd3f8440097a02159944ce013f047f94cca277009fa24047f892ca2770dca21c413a9fb3fc372afc13a0b556ed83728f793f82741fb630adc1e209d4683fe858c0b9b3f05a99b041a79f370ff83658bfb435944260424dfb60148fb7]
set_option maxHeartbeats 0 in
theorem stopl7_113:stopL7 stopd7_113:=stopg7 (stoph 374 1901 [0x8905bc5ce3b7a346319a3f180ff62121acea433877a3f593c47e31ed21ac90c6047df0a3f3bd8e802de0486702486320f0473f27c01cf24ef4e242f91d6d2c4810ebbd1cec2f608fb6114ea39b8d7ec6242b9214cbd1213c0908e0484337f182242da31215c8fae484b241f81051f3c90a611f4c99a3e58310a37f896fc4fcb,0xba31224c0a44793978355e2d1488b23b981221dea441a31bc9a6e07e7518ec968f2647832401bd6fd21fc90f64833463b3d481f2477f0a31d890660478b23bb9da044003243b91fdc8f3647f326fc48733b12710ec4757027c521cc8fde47970df82ecd7e89027a08eaef6ef04f8bcf4e37e8eaef680521cc9c424378f5dea31,0x2122cdeba848af7a0915675462bc5a7a2453b9c624518745227c08356010437075df44f8c5ea04211226c9c148cfc57a207182c3758e739718e0a70448870244]) (by decide+kernel)
def stopd7_114:=stops 40 [0x345fe70255773248fe0b15ec1b69fc00263e9012a8325824ff193b8061a56e80129798698507610ed99180a304ab03ce513b88e4121f02892d444808822a013f4968ff790d17e115049fc223d78047bfa3df51ef6892b431ba0bdd6f0880015ebf]
set_option maxHeartbeats 0 in
theorem stopl7_114:stopL7 stopd7_114:=stopg7 (stoph 354 1149 [0xf877d198817517a7173f476ec29de948fb16ed18e247b8123cc091de744487d109d042475bd75091cef41238cea71d0f47d1de91be51891b61235c51ce748d324679232d18ea45b8638918e048c30245f9d042459bd750915ef4122ace9c70463891761041ab02050fde83a916e22994466afa5c34743d0f41054624738c91d9,0x41c91f6438357d220c3b0e928e0429c113e2489b3a9c4fa39d9d8c4943023b1249f9d05d4ed24ed2dda33d9249ba5fbd24cc8cee39a497876922e492b17f31da4899249cebb490f24918e63b490b248f87692360491724899243c1a485bd8c1665e9c1e7e8edf894907170d042475bd75091cef41238cea8c527a2481b9c6247,0x3a92864937248e72457937e924dc091c61bf48ab3a0246bd0493f249984e821248184914e05d148ff24519222c8ee6578ce723349473a2fe910ef52]) (by decide+kernel)
def stopd7_115:=stops 40 [0x296bbbe2510f6bdbe1d1f0a400519fa4cf226fb4513b8447bf008690104ed094e1a498944fe13b497a08a21bd4f6111efc021a40413f443c87f000a367e17941999447b30cde232433b7de8867e0fb04ab3d0ff8047e617788bd885f702fe21504aaeef837f]
set_option maxHeartbeats 0 in
theorem stopl7_115:stopL7 stopd7_115:=stopg7 (stoph 387 4686 [0x2ce8c760ce8113ecea5ea3325c535af75389257c62a0ba0271cb7495b19aba090842fa4ab8d54664ba492c6af745254c6ea2aaa3aaebae71cb7494f1cabb1827ae8cd1ebbd9d5257d2e92b68c5751255c92a6494f03a9c42246a27ced5d4e20495413d5744082049d42f9faba0cb89296af740a8a551553b198c6fc4ec64ba04,0xa4c3865a4cb856bd5da29c49932568102931e041ccbcbfe9316498702b7840882f16241e18e223d460a120f2362b599f2e58a0fdda4c1b5cb4ec498319e2b7a096292fe497b092ee014711a496b330d0028e968cf0c27af00a3925cc11c44f56496f0224bcf0698decb0cf496b5bd00af91bae733d2e70d259c1ab7821619e9,0x4935ef45dbdd106786adee8bcf49ab463b08e3b0968cfc9657e2cdc96ea4d18963a934e769268c85dbcbc1dc621262c805bfa4cf9266c68660c7789]) (by decide+kernel)
def stopd7_116:=stops 40 [0x118019f851d968137748bf8be4afa028a008693f2c80816a82af0fe00a3126a0b547efbf197f0bb944ee273009f8d4411109cc1206a2513f89cca0e8fcc2eef8d47c5af656f289f5efc22fef7e013e21a5fd123f7825fd503457728587f00519f8344876ef]
set_option maxHeartbeats 0 in
theorem stopl7_116:stopL7 stopd7_116:=stopg7 (stoph 339 4713 [0x37df3ef910ac42f9eda7bf63b097ae5bb98c02ebf75f8a11242382ccf0e31042c33cafe31dfbafd656318c16678031e3d9e86057b8928a5960a511ec62964f78ece06d3d90c1dc72615e614a4b94e2097bc34cdc5ef8c96ed39ef41e84725bb1dcc67a18ee182bbc45979fcb761ea7258b374c9142240b00e6e6c8737bb65cbb,0x27e68a5c67b9fda1aabb2e33106cb2fcff5e7e4ea5fac2bec1c1bec1ac13a1bb1884f9284f88f7c657e3a4b04a4a27e6bb04752afebf5add2bf9fda3ac128e92122085d9f9aec53ee8941763aa5f718a5e305a77a8cd724b13e4bb08e67820908165a151ef8cafe4962e89793e]) (by decide+kernel)
def stopd7_117:=stops 40 [0x1118fbb90cfdf7a219f83eca33d0598bf7cf8008cfe12ff11242f6ffa213fde08cff014428487c887f01f19f880d7f49baee1274fe18d0050f9fbe3c19343f9a08cfda2ff38f728107415582cc87f08c00899f82c50792bdf04045a7e09b5fc74e816728bf]
set_option maxHeartbeats 0 in
theorem stopl7_117:stopL7 stopd7_117:=stopg7 (stoph 436 448 [0xdfda50d97bd392cd719ef8c76092cd72d285d2c76250b81da73dcb1d880364a0725ac2bff75ffa2281022ccf496f28c97afdd7e926e1113a2ccf055f828c11005def0c1284c160696aeb6588acf61ef49af06941e3dcb4b030156e8b371283c9c767bc772c15fe2bf8c1422b063211c412c7d8eb962243b0f509e88d7ee8b37,0x3c908ec02ce11a4a3346251791ef0430773c81e0357e1626960900a1272c3ee32bf8c569456412d27dd18941617bc96b1c419ac4afc13de9271c908cd6d28ac9436afc057bcb48c55068c4938666845e2fa4c984b0ed5faded4a272511abd287cb7b42c1d92a92e640e16f75fb9657e23599ffbafd24ec22274599f2c463108b,0x929ac94ce4a6305b47bc923c3bae02c6d86a94be4a5b0d7e93ae48486b692f60717094ae4a53252784196978aa4d2cd54c93362c4725159292c80be97be5c2d2b15459dafd274ccd08fc5f49977b96218922c948e5bda94864a3f251dabd28dc49161dd32ded0b1762aa4bb9038984161e2be5a14b7b4052f788f3aded1afd27,0x4bde0eed80b1f0318cd091c2071b15f8628342537]) (by decide+kernel)
def stopd7_118:=stops 40 [0x81227f009f82349a7f008693f2c80879a9fd50515777cc8026c7f851422bf0493b46927a0901454880444547cb87ca83a287c98fe113f042b55bd27600927282c80875a80b2a0d6cbfac605cd9f94d5817728cdc88a111fac408ea7f84c084b3fa4c7db980050fbf]
set_option maxHeartbeats 0 in
theorem stopl7_118:stopL7 stopd7_118:=stopg7 (stoph 290 455 [0xab2de31c19627b04925c950e1090da33dfbc196a335cb4e7b969506052d7b4e242fa5fb08e24fb92a0dee5af631c4ce7b5add3d8a5ad694ee4a4b2505bde4b3df2c4a172710ef185460a127837e4afc4a7f7bc34a7b4b07659ecf7a53b973970b0f25398924c3bbe14fa7528bd5fcb49df0a1259267dee5896497f57c89de9f,0x104e0e164613abd8e94725d38251c752a5c9c74467ba08471d18e076f4218e23d0ede7b14a8b2787b52c1576f112a1c1cf6bd960cd20f623d0c12a4c4b040882de218afd1088bd3884122325478487d18a310243e044a8b462f6095161124d877bc2422f04121b46]) (by decide+kernel)
def stopd7_119:=stops 40 [0x8a40019f85a53ffc61a57e811163eded0e5d05925ff830116599f824fe0a12cc74a8b2f74009b444087f400a5087c7e2f947df8c9fc22900067e1694fff18695fa0052823eded14450c4a887d048d0e54bf82fd4081eecfddfe5977820a3a9b20b408ff7]
set_option maxHeartbeats 0 in
theorem stopl7_119:stopL7 stopd7_119:=stopg7 (stoph 319 4774 [0xe89178773e83c58c1295ac9a62a1935b5969993122b05959d22a25592c6843aab16852a987912996af68fbf6ca7141d41784aa22750edd12f6695d425e3b9241121112e123ae574bfd2ad6ad6e6ae89d92c8edd1986e5e32498c0b273aee46aa6bba549874ea768fb2f914a622eb14bc4ea358a7182ead73ee630442f3e54fb9,0x489443ec425ba0e960a229c7476eaf718a465ba21dbb27519ca12044f92e48165e743d08a3ae51740a6b3d9075ca26bd47b07446b074d67a9fb937508e08bcf924f67d98a83bac40510cdd166e092ea198ce6]) (by decide+kernel)
def stopd7_120:=stops 40 [0x59014a8084e2849b087f04af1fcc465dda0aba10e632f6e467eb5c97f321c64fa1573ed0724faf3f18221623e7d2127ef9d240f9b4fe110005a53f1fd8ff382d2bb976c7f8df108040688c6905674682408821f3f4418fe14b3dd002c53dbefc62cff]
set_option maxHeartbeats 0 in
theorem stopl7_120:stopL7 stopd7_120:=stopg7 (stoph 502 4808 [0xff6833a5b592d9c8034675c350ef974b7725b982cece83bae5a096de7424552dac25b392cfc6ebe6a8135ee6d74d2c2699d98c9bc5a762a9f041792542cdc0b06915752d8c25af92d6ce896a6198acf52d5c07a5a9938e8b371df6022179f18add166e5a6e4b4f25a582ccc08965e7676aec9175a5a184e553e5b4b4773ba3b9,0x2d0cee952edccc8d43e9a9f03d2ecd59b52ebc97564ba725d1a31de97364b9f09736496ae3354b9720f0fc695ab44b9304b1084e91ea72a7eb4b4fc10660b4309d4e3a235c62775a5c7bd235101e970e0112e2dec60cb825c180b3f3a971e4b8b0889d161ba5c3938e8b3712e0c49461096fef40dd1fcd12712ded1884e8ea70,0x40da1d038d45c064e62d43055464c0f09816007f3040584c073a98064bff25fd92fdc97e64bbb25d1964688f76a5f784beb25f3a5c4be3097be758e6a5b992d2d45080b0ef984246e125ed84bd7024661d639a97a64bcf01696742d1c84029d9388f868029604bcb3b18900b25d387cb538ea5e39d4bc3564d4bbf25dd92e7c9,0x98360f2b7a0881424730490c3a247e828a310247e052edc52a16ae04411c4737448cc97864bb309f1de0884c174ba60984168e4bef097a6014b03a25d784501a16541a408e891d82d4c0b0e46c52efc9756501a23d5a982e752fac979e4bcb005a7825c04d746ca387b35304c97ce744ba70b2352dec96ee4b4f25a3a4b85975,0x963f96f4c27020fe0984624a7260f80494c]) (by decide+kernel)
def stopd7_121:=stops 40 [0x112022059a2250b3600b306fa12b40166309425e87d18fe110025e2274205a1c7501be8fa1449fa144d03eeb7844009fa247ef2cbf82949fbea024113854205a340df2a893f42898540fba7f0842972bc027e08d2a9fc017e27144ff]
set_option maxHeartbeats 0 in
theorem stopl7_121:stopL7 stopd7_121:=stopg7 (stoph 500 4874 [0x87fc1d043242d9d2d305d05205349c0c92bc3c1e928929a40f2f05b18bdd965e31642f9681893182d7c1788371923aedf2d9682f4c866a19dd45f0df7c88719cc92ac3c1614f7092fa40f2b05ad8bdd977bb4bfdf2ac1030774848227d076f468e88574f05181a2583c0e48e739718e0889623d0780c3fa70496c8495c5be530,0x86124b043fe9c743242ded2d3102e989b714694aca4e06496e1e1f1158b20f0b82ddc5e09d08e0718ad07fc23860f6090c98c1265881d94f0d6821ff92658f0b8345d23a2596e5c28f94c15a11c1082824b366319a8c0d1ce30499c092d82dccecc62125705b782f76438c98c74663c260b6b07fc4178486124b74442f060a33,0x245ef2f1114392585e63cd52c8bde5f219ef1e2f05c581042f3d0c24969958d96ea2fc69b2084089412c780d18347e0d0cecc445e9c5cfd1e2b0a7f849bd224d61462049ac08965b171868ef674ea72848ef4334211c0c960f138ffc63a6142e1cef90c5da2c285c182f2438c91d1dc59a3c460b7f07fc417813a]) (by decide+kernel)
def stopd7_122:=stops 40 [0x4469647f08c05fabf0459778355221f5a8fab0482c808a2a86510fa9004941444587d381640434743d187d28fe611ba208cfc296bb82c57b06ddc42588fea97704ddc42ce8091ee21c7c3f8460004cfdd5a04ddd25c40206fa342fb049fde7c2102cc16abf]
set_option maxHeartbeats 0 in
theorem stopl7_122:stopL7 stopd7_122:=stopg7 (stoph 329 4129 [0xe64984614e204238218261182e4d2e57b4cfb263793d313c9a163d1345c26899d4c6b094664d07268981576f4ce326339310ded098c64c4b7b0b8f7b498beafa60f83a60d9343c3b2e4bd312c26859341c20b302f0e30492ec3c66150309399306c9a0614b4cf74b4ceb23ada533fc267d844c4f08eb6097257e99ce097318ef,0x6394667a449864d230678125f855d0859e0a1347dee783a24d172142c963c76374928bc99ae4c8b3bd0ac4cff26439268d8f5020d33cc2b7a71589320c3341a619b9dd0b9f0fb131fc985e4c2b2ba68d84330449dc173645e0906098561d08e24c7b26298cfc3b7fb498ee8fa6138633de3c6e0b970220bc47a182613896ae98,0x104d3f27134ed189a76134dc9a460e11c4d2f04704134cc08f534bc09a5e8c4b54d2b204e62693bd0f74d2708054ba4229c51fefb92]) (by decide+kernel)
def stopd7_123:=stops 40 [0x28e969028680a74065a4410853fa4070b6f178a15fcbf8460067e0a504dbc28280bf4087a03dd3f822cdbf22051d2d2050d014e80cb6481b1a7f044adf640836de1dd5fdfedefec818ec6c1313f6099243e7d58808c045b3f0509663a5459bb826c1aaff]
set_option maxHeartbeats 0 in
theorem stopl7_123:stopL7 stopd7_123:=stopg7 (stoph 266 4943 [0x6d9e6bc2c874d9222e7870f9870e67007140790e5706e195c0ac5b2883d8381c9e9e7b71b470739c501e796c8725b3d3112ae63c9d5b97b435860030e03884703887238061d3ce1d30503ee02e6b739b72d6a6072184a1c38fc1e6dc018701441ec368e90e114905ee312f71896b7415ef08bec32faec5af3fdf7fb22ad7229c,0x4e8f6ca4c5cf0e1e40bf5c85e182f2c1c2edc6780c3a4038826d8137c1c4444560e123d6ef6be1d3001132968399f367589bfcb61c40bbc1cc6013f083b870a46a1cbe7feae3a52554d5f9db0157617dc55a0ee3078caf572987659214055c83d17dc41cdcedc872f5a50eb3083eb0c4c3c]) (by decide+kernel)
def stopd7_124:=stops 40 [0x112e9fc11ab7c1960eb6de50147bf832c14edede032dfd0808ff048950659f3e83357f7bf0880fd5fdefc027c43485eb426ba1085112680e142cf924177a342f14448a15fd0aca9fc230033f052826de141405fa043d01ee8f7f0459b7e448ff]
set_option maxHeartbeats 0 in
theorem stopl7_124:stopL7 stopd7_124:=stopg7 (stoph 317 746 [0x6526d1667eb02870bcf1ad383c9383c9c164e072701abe9b7ed6d935b36871a25bcc3a6d98792c253ea6da1cc6f53c4791c2536a81a1cbef50a6ff937ec3c7e4df7089be64936bc8384f9e110e1cb6af0e9bde8c4deb26f39378c4f9627d30727c30353e124ddf26ed9375c9ba64dcf070423c8655f4dcb26d39085e383ceb2f,0x72739939bc9cd61aa327338374c17ae6c5a81398c85005dd9384c0b9d40d0e5f272f9396c9cae4e5304fcea81a9c9e0e11c27e320386e7a31392c9c8e27df272183a7138fc9c764e3713ed89f4c1d38cc271984def01cb60e4fae138bc2717937cdea7159389cae9c464e1f26e79386c17a60bcb074e171ad385dad36ec9c26f,0x58a25a1c4eb7275984275795a755a3c43932057835869c252b27538543c9d46e76cda1f9a74f93a6c9d2e0e4a561ebb0a8784a8cd9b4399c38ce2d87e61d3a4d6e45eda25b50353a3c9d160e354e0dd705ed9b06941b4447b01e60731aa06a72fa9b6a74393a0c9cfe4e5f13f5a9b6880e35368fc57a6da9cf68ca6da9cbe4e7,0x20713b1c6d3b0c9d7e3153274d93a4c209d7e34ab274badc4b629c43976b0d3aec07131531a5]) (by decide+kernel)
def stopd7_125:=stops 40 [0x168286ddd07ebfbfd882d7f32aaf6ffa1b32fe11800133fc89683ca87d890242ba7f088f7e010d029d0c5209861fc23000267e141407bafed83ca0a76f689b4314a130d3f84600088b3f7d7902245a3225a088a3f8460004cfc28280f75fdd04441032cffb]
set_option maxHeartbeats 0 in
theorem stopl7_125:stopL7 stopd7_125:=stopg7 (stoph 306 5042 [0x91b11289d6f88a87d1329f7348548381eb329b01e444d5c79ccd6c50f31e2e5391f07094e714d0f581c544d32bce801871e8994b88a83de6bf99498cb18fa1efc5b63465168cd6650e0cb53d186506d65f3cc4a6296b651404fc6d36e64531475b2cafff0b5e1eb42628079e7c2d7a7cd087d0b24db2d4f216ca1f998a7a6d87,0xde6da7b4c40ba04a661ec30a8f84aad72a6aa85ef8bd38271c14c433bb2d1781d3102e85e9c0c94bd22a3690bcb4929787afc2a3612a705e59074d87608cb907cf62867e615fdca19f78475ca0cbc34e7babe69396db43586876422f51cead5a6686e53ce0cc47a20c43fd6781e03c884703561ca3818bcf4e20e2c671981cd6,0x17a7731d375a71]) (by decide+kernel)
def stopd7_126:=stops 40 [0x294136f0a0a03dc7fe42cdbcc569fec35f068e46de89d413b97f08c00099fb6c81476ee3a147bf17ea3ecc810dad00cd5fc223df80434568120d4c3f84600b4cfd13e5fc14aa042c76de141407ba37fcb2efb591bba26506a65fc23000267f68286f7]
set_option maxHeartbeats 0 in
theorem stopl7_126:stopL7 stopd7_126:=stopg7 (stoph 327 5069 [0xad3cf19c66efd97ebf43dd36b2f9237696f111f3708e6bf53cbbdbee4be82470dbc1ba8b68a654feb517c8997a1646ed6817eb49dacc5306ddcd2fd69e7fb3ec0bf5fa5f39fe22d58da5fccd577f96c0be43dd4d42e3ae7f381787e7da80a7bce8f9bed8b05a2809fba068253de347ed3dcb3964b657fe9af6ed38f5a176e92f,0xf6353677658ec4a5eb25eecb59feb3354f8c425f1883253f0f65812b374a908d49e0cc40ba17a703253b0f638548c255eeb5215a9c7463837c36494ddd6a8447bd9e071fa1a05fac4279ec7cd3e0b2bb7fd0df7ed0b3e4da298cf57b6c7cd753d61a7b96d79a7c0e3ae31b4f938c124d30f27930bbb117d890ce99932d4d1a5f,0x9bbeff797eb4f3d01517996b7b9697885f3db34f676ed775814ca9b2f5f70d95eda28a85e23d9e12b7087598754bcf0f7db48a3e9ed3e5dbeda45413e9]) (by decide+kernel)
def stopd7_127:=stops 40 [0x3ed50ca63fc10463608783dd9fbefb45fe12de0bf5fc6728fee1f35fdfec52abf90dcfb7fd041395fc1160fc282c05fb021ec07b966defcea90306809b27c61a04dbc17e810f2c9ff823df822d7f050a3fbaa40c1a026cbf846000590fbf]
set_option maxHeartbeats 0 in
theorem stopl7_127:stopL7 stopd7_127:=stopg7 (stoph 407 4233 [0xefd4e21bb99ca7a9838cb6bd1e672128726ef843cfc24fd308660a1b993c3da7079fa3cc64f128326ed83cec9f9e4f8cf41433ba84bc5383cfd1e5f0089849fc9bae0f377a9f964fc7028f7ef0ad50cfe58c72d9e8f2d8cfc49ec9ba610f3327109ed9fc66b971e36c4857a1f5e4dcf073847e8d53e8ded0c0d2e9553e7d2ecb,0x713e9abd400c4a961ed70895f89f4c076587b4c095dabc3884f13fdc9fe613fbc9fb6969ffe2da7fd844fcf27f5bd4ff727f993fbc9fd613f9c9fc6af533f28e5b0c9fbc131fbd1e6f26e59362c9fbe258a76ee9a6e4aaf57aa7a7831e6b05f180be773cb23c2396e247fd4da7082f8c29f9613f6d2d3f5c9f9e4fc725ecf51,0xcfe4e21e18104aec09f9e1408c0a31064aae1ee3212cb26f584d9717a80f93ffca03640ba9ffe5f0b43df592a987b7c84b1c9bcecf4d9321e190921e98435baa02e8c143cf20d6e92a787b6c225864de326c7a33dc4239ee2a0261021b6879649f764f5b01d403c9ff64ffb21e384fb727ab9d3e26a77bbdd3b7c4a96500b250,0x2705410c9bde101c53d40ac9408ca03e501728099403c027e1413ca096502f282392afc87ae27c328218140fca0765027281d93f6c9576437b7d6d27f70252e4f50370a0661ed327a7ed8502f7a9f9e140aca04e4ab713f98938c3]) (by decide+kernel)
def stopd7_128:=stops 40 [0xe7d5f0a7a3fbce4162902083afed069503a683d34123a6f0a08467efbb47dc90226aa7f000bf4fd607f08c00cfc14a09b7b60a082fd9fbf7bbfd602fdb7a1651f6e4089729fc21e013f08e8fe68bf7bf845043c033f08ea7ff8c34cfc14abbc21e0bf57e08c5aff]
set_option maxHeartbeats 0 in
theorem stopl7_128:stopL7 stopd7_128:=stopg7 (stoph 297 4154 [0xf85093284784f3da8459417ca09e1421c283d8503f2841941fc9e9fa650372141ec9414c9029a764ac321ed941dca0e6506f28358e6ac9fec4c86250b0f519419c259e4f122f5063282f8505b2829843db24e21efb5a70407b9c25a641dc610259e03c47102278a05e18e27a82985027270413d40ed18a0ae50530a08e908e6b,0xde8cb689ffc20bf300a50c7286199faa17e50bb065b50b70a859bd5093282b99a7e193d9d2c2d9e8f2b937fc9367cee93daca15e150ab26fb849ec61e5305f793dac185f58108e5b88bd4dfb26fb82fac318a0f63dc6205dd62b7ffa1ee2a116255b26f9855e1e31429c9c50a30c713f3d18eaaa13e4f508309e0a1365097283,0xf5435c09499434c0a31064ad61ef32128f272580f4717a86793f5ca19640ba9fae5ce3416b25670f778128b272383d0c84ea195906be60fb96c958c21264e432f47b4c35e0fa295]) (by decide+kernel)
def stopd7_129:=stops 40 [0x14fb01cac042b3f58c0b9846de1774161a03950786869741e7afe109fc260424132f6c12767efb7a4cfdf6e619fbeee233f7ddc867efbd10cfc1f6af5f3e01bf08bfd247f730bfbfdc45fe42f6ffa20bffc61a0410fbf]
set_option maxHeartbeats 0 in
theorem stopl7_129:stopL7 stopd7_129:=stopg7 (stoph 599 5171 [0xd0f530b4468888ef6bb9c3506b50f7460e72d41ac24d70f39812df140d10f4f09e258f50c6d5e0e7ee789636af46204d39dcc3dc50f3084096f3a6aea1b5ea0750ef28758585f2a0beee76d3a96d8a875ce36ab06556ed5130d30ffc8a5ca1ce4a1c650df57a86dbbf8ffc8a5c372e04b6c50b507a58afa12bb05784713fd04c,0x83d8de8e199097989c6d7a004fc2047fe8e777346ae99b5aa2bfa4e0c627839bb5021195b812b50ef286d9097589d6a0f5b7aa21614eafea20e1c337a2aaa7885103287f943dca1e650eb009f8ad6320d45103028c41926f879ec84b9c4f340f57179ded50ff0943ec0d978a8d6e89f3aeb1b5991959816b24db0f3b812e313e,0x27e36bf0a893a33dc4ebdc6d7e51274620ebbde873f75fd449ca1e6513b46289b92899916ddcc9a748da95093bc3d0e04bec4d343d9c0a25e512b1aab97f512706586e9530df2877943ac0a246c2f9517cccda74adab574ebcc6d7646576eb5f730d712759447cffd288d9445d5ea22650db2887bbf849d61e833ff425ee26da,0xa8b7a31440c9c3aff1b6394620c93ec3d264260e25da83dccea8a1945ac28b39458c28a1b2f69d0b68d5d515f0d435456c9450ca1fe515709454c28a79452ced978a27cebec6d860cb1dcebee61c624f70f47909818986d787b78cd5a9451c142a21450d9835744da557543dc24233169d1b69d5d24f30f45812ff132d03daca,0x31626ab27a8c39460ca216145fc106acedffb9f3506b11e808288399e3f1bdb7b5f4259e23f0fe1a11cd69c1f4966884078c47bb64f0f61c65bfcc04fc14a893d554516f3aa2a651471d838db3c4a0e1e9f28919443c9ccd5a0825e610517b09ea2ee1d04ec0c6d965173128187a6d18d7b6854408424ff0f4b89c683ece1278,0x730f55ca32e3d0b278f53bd14f1313128d1441ca3268fc944c49b41c3328c78bf09ceca]) (by decide+kernel)
def stopd7_130:=stops 40 [0x2a04dafed032500b5605dd80e53029420214f9fb40c908805283957f1568044001d34fdf863f844003d34fdf821f7e3fbdf845fc0091d3f7de86897e82bb4221a0d6d7f004fdf5eb19f85cc132f75818535602d5817760d3d82c3614c540861e10fbf]
set_option maxHeartbeats 0 in
theorem stopl7_130:stopL7 stopd7_130:=stopg7 (stoph 438 3252 [0x8e59470ca376519328c784a3be51db2789475ca3a647357b7b47abc9473c81420c93d109c83d83319cf6f68f5593a0c87e1c2787a28e5927a8e393c3d8ea07f97b51c357e2579946fc95c64f44232787b146ecdfa07d87dba99f651b7262793c51b328d7946ac027e4e082b4bf9e279469c78564f4f51a3271467ca33694ad7f,0xe6b411c573a12b28e20c428e381fc62075db8ac1608a30446b0113e30447b109482ca40e14212901947fc251c417ee10c62570d63e82a3358885651829d16147ec098b90fa0846b47b183ea747813a2c07048f5d3dd723dcb1ff9857f18c1e627fea3ee1205108ca3e651ef28f59479c7357b7347acca3c613130a0fe510b27a,0xd493ca49613c300c4b11987a9e292385243291fbdb7f0b7d48ec2a40e669ea46e522f065b522b0a91393ea46e52333a9cf6a45e520b02903948aca44e52232ba90f879db0f496961666290d852172909b5a0b718ab4688a41e51ff008fb108fc52030828ffbd4e20c417fe2588472589eacb7a17b18e05fd84185fb834896208,0x466b961e8a4be525b292b9494c28cb620]) (by decide+kernel)
def stopd7_131:=stops 40 [0x1edc116bbbdff05fc1165faa050a77088f7e010d1fe18344b7bf343f2c7f7bfe0bf822d3f050a2a0c1a77e09faa34ca777bf08bfbdf804f88697f44b793651f928c8813621947e383f157f7bfe0bfbdf822d7f7f7050afea8136f7]
set_option maxHeartbeats 0 in
theorem stopl7_131:stopL7 stopd7_131:=stopg7 (stoph 348 972 [0x294994a8ca53e2dd4a6c1f6652974670ad329a02a526528f29458b75287084a41e14e2941949fcb7a6a71d91f1e74a4f68fa9358152730afcf6e9b9ee7b7960823b1e752636b527709938a06d18326534962a4e6281b4684526f09918408a4f6022a4d608e098f9499c21d09325a02a4c6325a96e4d104c6d2cf67bc9dc5a4b1,0x219bde183e4e32da064b79e5a4b33025ef4b13466b96f1c0ede09d670bd7bfd8885e76183e46331a0a576e7962b68e756ad4adc08669cb620d4acc21feb04085b52af086ac2396f1e0823bb710588a396cd6029c416c4310e71ab671c56d06211c56d06292b058bc72d89c72d8621f6e38069ec4a52652ab0854a4c2052a70c6,0x8452cb7a2149c56c438c46d8d132b5bc502963b6c68a586f55dbc12ccc2115a314afc2]) (by decide+kernel)
def stopd7_132:=stops 40 [0x38d835d2cdddedf82ee08b050a374a2a0d74b27fe00a147ef6e11777b7009f10d2ee896732ba3f6505928fd74c88fd547e9a3f451f9e821944a1aee111efc021a3fd5225bd2861ffe30d30caec164b323043259bbbdbf054f7]
set_option maxHeartbeats 0 in
theorem stopl7_132:stopL7 stopd7_132:=stopg7 (stoph 515 1994 [0x9d087de963e4ec606a5de52eb678a305dfb0d72de392dd9c7101ba3d0e335a49f9613dfbc54b9d2d4b8ca5864fc77bd4b1c3cedfbfda7f39d4d3f7a96364b172969bda7f190c4ca5bef6819e2f442f076d4b5ded3f7c181e0c0707a2969852df20416d06a5b64bd93df7fb54b5c4b10f52969825eb431cb6503e052cf73fbfd9,0xbb532b2993b5e78471299194c7c67e1dbcf44964e4b230a63613f8dec4f8bcf18e076f53170819e2de84ee42730bcf48e0bb708e5bc76251c0ede3234ac16a626005ac2298784fdf0158e152f3d580e9ef5da98594c1daf3d2386e1ebb8e4bf7efd8c53031ee58469f46297f909fdef52fb067154bdca5e60c170060fb9e5fb1,0x6b0a6ce5363298b851d87bd14d7c94d6c16c433dc2a9ab94d4ca69e8cf7dfed530f12c54d2d19e894c6c3a810625a90b8d68110ec2c2a68e129a195b282b09ee954cfc299d805ac73fbc13f2c11cf7abb7a99b93f1c2999bd43b119c96800601560db282716f14cbdcfeff7de0a32d868a08c7bc37e73dcfd7bc4fe77b134cde,0x1d110bc5f2d4deca57652670607810f50a431c97537f463b7eb54dec4b1f4421152f188a0bdce29bb8743d3d074f72d29b994aeca4c6358211c7430c23029b9b9e5fa854bb62220063d7f34e714a696f54dbc031e576f14d2c900c7853377a09ef14b1ced5dbd4d2c248d3e053]) (by decide+kernel)
def stopd7_133:=stops 40 [0x111242f6ffa213ffc61a08cfdf7da2fe14f47f79c81074fe663570166b3f331916166afefdd1dd6200434405fb1630ccac164b09b2a04590fd9fac4fff1408b34cfccca843f2c9fc117c11f8447b7008689f18698fdb6251414258ff7]
set_option maxHeartbeats 0 in
theorem stopl7_133:stopL7 stopd7_133:=stopg7 (stoph 381 5344 [0x87a08281b53c44c639212120293c4244bd89f2e4fc68faa455ed03ec4ad899b1234f65f281b2f729e50262296fa9510212dbd40fc68faa97b8c4f97318faa2055ad022252df52a20467ecc42d961ed05b4e140db9d34bd1f3307a3e8ef95192494739e538c744cfc31c416b0484ba89f425d4bd83b32e41d5efbd2f7ba083a7b,0x98cd797e450dcd85856ed44be98abdd415ec2389f2c8a9c63522f6941b8247cdc27a0ed3958958c41da09e6aac6b183e7e42010c2ed63265ca0cd25770f9da4ab0b24a001941aba904686bb55102f271d3592b9bd1f3700fb85d5101f15e7b16b4f6ecaa97f4a6ab0eb72a48940d806fc2ccf60eeb2fe14dd62d6e5548a01bf0,0x46794043d5432aeb1042040ceb22b6f20a31d3b131e50661ea9beceb22a57a80258e74]) (by decide+kernel)
def stopd7_134:=stops 40 [0x2768b147f1a251d0ccebd844000b14fd28e0cce3f844003c9476f7e1101fabf802fc1b6c91fc200db7efa3fac602fd80b5605dd80e5516042b055a111f85dd01ca5fe931f6e619fc4648676fbd10cfc1f6599e83245f8008c7e923fb982cff]
set_option maxHeartbeats 0 in
theorem stopl7_134:stopL7 stopd7_134:=stopg7 (stoph 528 5282 [0x4d225f43876544708175c631027538a82e0429cd8534f29798633d4a88677aa1f94d9ca87653033aa86e25aa19950bc2028ec6c2a85612a1386dca54237a3e16541f2a0d9505c08a81e53ff0334ce8534b7b41fdbe4f7ff476daa09870ed1887c1c2010c2631020d2e5a10762e07c0ca7ae1105ace876a815ac244f84b75466b,0xcd6a8261bdf7b1f96f910211c1f172a1b80430910477a9b5a58cb08e1d91810f89929d79d53672a2b8543303314addee4d7a7c960a606542f09f52ff3a084a85604a756535f06218c409d4e2a13810a74e14d6ca5f6b7540f0210763e1507c0cc53a33aa6ae52f70a566f71545373aa2785512d5e5f53ff21f0f2541b29cf94d,0x4f603cd00cf9523ca91654870941f8067c201aef47eae033e54832bacaa78d79830ac3ff0c272b82115f9d51fc1faffb57006cc2f3d5d3f4f96a8f6229a0a6de17b0f6a8ce769aa8ee8cf6a8c61f1f0a2df2205504ca8be2fb3fb1c3b2a2d89d0ca8e64fe76d51bc7a3e3611ec106312a3599aa339518c196d517ca8b61f5bf8,0x9e9c418218661d14a93603c630cd03cead525ca9263618c710be77463819baa49841b8318ac113f358e88a4f1422115ce84ac23883109c703075e781f13f0dc1608a30446b8d0a782513b6da8cd713c1af7086178067c027e0]) (by decide+kernel)
def stopd7_135:=stops 40 [0x7f9a3fc5072289493de7044fc4c212923f8b14227efef0fed0feb1fc20e113f23a83fa5038641071c8a1e9c020efe747f58cbca6ac05ab02eec1a7b0586c298b061ec14fb01caa44085634088fdd2c08dbc1ca83cf449fc22000a5a7efe51fdeec2203f4162fb]
set_option maxHeartbeats 0 in
theorem stopl7_135:stopL7 stopd7_135:=stopg7 (stoph 391 5415 [0xf25ca5332e702b10f59d21e8b8134b714ad4254aac9d650e1f95e5309b5c886e4f32df0851ee3048541f53562d4c70fd189e4b6d94c59421a44d0c9cb6432ab095600c5909a183291f80d14ac6c67a1ee793ce05a95dbd7bf61ee5957ed47300c270186e76315bc74411cd60a42427880c5129e24f3ab38e48093cead3e30431,0x8c92bfd45a3310d8a5e498c0c3f3a11c56ff5201973580a473dc310853818b128f8c12587084b80288fa98242fd5d086b39a25830abc2bc0bfaf06547e35ee95e8f64592bfabcf74cd10fc9a7ce44d2c92b64355569e094cba5e2c6489ec3016f0ae5582d764979a887e13d87f3c501cf0ad402d9253019f113340415878e690,0x50260c8b97569c4c1d924077c1afd8fea4258b0890898b33ede91ccf4232e1acf402a717b]) (by decide+kernel)
def stopd7_136:=stops 40 [0x86a87f52093bfed1a148a0d0cff79f093844253d129a40129682c34c45d84405dc8d03951fac405fa193c9a0aad1a1bea121d0c0688b9430093445ba3425d2681c347fc84538fe14f2089b8aad0cd288b54130a0b2d1fee539feaf7]
set_option maxHeartbeats 0 in
theorem stopl7_136:stopL7 stopd7_136:=stopg7 (stoph 348 4297 [0x3806bc387e2bd568c2acf9566de88c6211667a86b851822358092c50d302ac992ac194fcc2a19e04b870c712b258f0fabade0269e4bd8ab2e3dd7eab1e1113a2ccf55932ac781238c37eab16054b82ac38751ffc09bf77daabf85e7aac1955fc57e2abda5d55dc2554f2ab98556f00ef81d050cb120e8084735ba7b58e4b8bcf,0x1dbed575dad281c9d110816fdd83ed1aadaf3dbf48030a5adbd9ad574ce910d6755d32331abf55cf0aae59571cab8601af6b9fe65e653fb556fc3eeab7e1efd56ec87dee96a55b72ad9956bc65de0556addff355ab7baa4594feca06607d0c188601af47e2ad3938ccd60b997e3e8e8fca12c888eca91601af0fa38bf1f530fa,0x93e4c6b0429c155f709cc601f5b082abe61055f423ebe4e630fb581f5f03ece1f5f2af793d084f102250b8146214e2041f670abd61565c2af383c1579ca9966fca38ed531c9c1be32111f8a06e4f1578cabbe38e28178752d7c91ce55db255d71aebf2]) (by decide+kernel)
def stopd7_137:=stops 40 [0xa0a88c34460a181d0c0a58117e8d0bccb00875202a20263f8854227e4b310111fc77a113f807880688058fe241089f97742012424110ea1ea404830074fef6e613f7bd11f11fbcf880c227f0053fa2f4f6789100310010fff0ffd1fc17e5f849cc9a84357f]
set_option maxHeartbeats 0 in
theorem stopl7_137:stopL7 stopd7_137:=stopg7 (stoph 346 5092 [0x560f7a3f0e109eac1e5725a3204bf370d05795e88fd7811f9582ca3f115cf456070ac967d5e7b89d51822d1b92cb81f730877a8538483d94710ef15e6bbed03a1f06a464045361580c0ae957fca14635c229b0373e18e235c638abf648e25ec157ec283481146c6307dbc51c40a710a73d121d8a23e08213d5f69ac1091dc66b,0x2ac66562f197b958addff3562b7bc4a95f07ddc189e01bb47e9589ccc2be23582e71f1f7b44a83f1601bb0fbd888fd1f83f0e2fc96ac3ef601bb578daf856232b0f957e7a231884599e17e5791f35809e8ac365ec109eac362bf779ae8cc3629756170ac268c0c4b3b18adfeba6b0108e6ff08e4bc684038c3688f8c125a708,0x3bad3db7e6b56473a008992b23a4e6e7eac86563f2b1d806edeeac6e18f3a9f219fe65f6563708725ef7378723703]) (by decide+kernel)
def stopd7_138:=stops 40 [0x12aa82814277a1105013283cb3dcc044fc50a07963f844ec4fe8953429ca14dcfb88113f13f829c829b8ff20bb089e8215025a823344a8a0265056e843d413ea0d2d09da81373f44044fc25a02013282b70101374ff017088fca1258118a85057f]
set_option maxHeartbeats 0 in
theorem stopl7_138:stopL7 stopd7_138:=stopg7 (stoph 564 4523 [0x6f0acd65667644d4ae9caf56632affae169a958d10c66262d5b15d384455e029e5aeacbe2f8acb6466062d572b2b8af53ff286d82f8dd1804d6c2b2781357242b29a335d593ca7c64035e44cb50b5a32ff1cd2b80296af43a95c42c200b216b01ab7311ee078473dd7f9fab25b5baeab2592475922ccb5fb3d10eb7eefdcebcf,0x22b598beea56af2b55a32bd5a9cac064a27235d8976c4ed2d5f156584052c10d62bc1fc1f3c2b5195a7c5f4ad3644c36bd5a5c5aae569322f8aba1fc568f100582bd25118970df55e20a6e15a2c5f56873a207f5683642df25a8012c5f57112b3f8014f057c67b9a978cc5c6b99f2bc4078e159ec5f56772b398400a7905f56,0x6082382823d7b9b4e2762181b4e251f188054ba428b62879812a07943bca1d64a2b20956a11a9984663e09c4c4e1e42b63856b72b5395a4cad061598cadbe56db0a851917c3df25f7462a059439c5f8dc98af56d72b6984ad9e56cb05f56c72a038d70456c317c96682b5f8331b2b5d92b8ad6e50e302219e0be04c3415c3303,0x70b2b8384ae0616ad389bfa7c1d56ff0adf6014b06bf63f85a3825af08203e9856f700b33c238ade9f7465c35a4adde8c5ed2715bcc3bd5bbd18a3065cdc2de0ba032e6b05287ba310a10226be25a682856e70ae7495bac28d7efdaad5b9c31c411e9392e6c74a382ca388325cd91ed1c97128e215b8ccc06335d7a2adc64e21,0x2312b4fba7b18e24ccb2fd2e2179e573e19fbf72b7f09f5]) (by decide+kernel)
def stopd7_139:=stops 40 [0x42b47f22223b84806eb010ac096b0466c4a8b0132c15bb087ac13eb0696c276a8004dd9ec2108042b025a81009960add02087ac13ea0404dd8fc233ee9604605dd05864001ca8211008ea0f0d0d2e40079e8849fd22089b82d504d646050af7]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_139:stopL7 stopd7_139:=stopg7 (stoph 609 5571 [0xe09b9bd4223391471009b7a3254a71829a1022318445f4a51884136b489b383d3de9cafd3888be12c7033bf15bc617e9c136737cd25b30fc9818cf71893826ae93456a63886109630ad0145aadb65a222b31619a51c4aede27c7e3c089b19754df6ef1319a6c657e1a5b4475d9ec3fe30ad119a1af9d4f8b33e4778cd38e8b37,0x395e33bf892ce75e3f18f5325a136992243825199f8e695c014b578ea5e9beae0fe09cc974c0857cb9bf5e0296943fa712b8865788632bf5cf78c4da38dbb6313c446a6aa88de488d677a6988ccdc08496dc3f2e3757d5244dcc31ed928279a592d53558c92a71088d65a9b4238dfa4f1ce64ff0cc6b1eda28c706f9d1f91a14,0x96bd9d9550bf2ae0fe124ba60af975aeb4970df55f25f058f48cc9707f76554e93c6f4624beae0ec8029e35ebc012d26a8633572d7cf95e497c13bc98ce5c014f7b80258f7d3133a4b25725cf7af91593b331a9f8053c6896335316bf8aebc0864be6a6ed79334316bda5daff7665a4bae1f9b063587413cc05ee04d71c43063,0x8ea1aaba9aeb85f938989c3c0ab8ec9282fd7eb89e6d701b3bab7f969d298d51c5fa2ff7faff7d34d9cb7addd1b2ea69fbc9a9b8bf2aa7436492f9ae0a2498764335b4fbab92aad8b42fb66d137722458755fdccd0c1be99efa4e5c76be5567626a3679123c7c361fcb60c55b6095700a58af9792fec8d0c530fe9a448b57cfb,0xdd9a74b69703553029c449701aa7921c06a1126c90cf5cb7d7b8862e0b4dddbfd343b371d2b8deac6a960b61c576e4f0b425d7045e2896a]) (by decide+kernel)
def stopd7_140:=stops 40 [0xb5646609ad40050ac8444aab0502c277b0882c04cb0796adcc02d540050a8845f98a48dc88283009960f2d1f835d829f609fd89116254d8281614e59019614dd51026ecec4fe8539429ba3f091b3b287b1f560bb610ad520636ceca1e4f5e00176bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_140:stopL7 stopd7_140:=stopg7 (stoph 637 5642 [0x28e4bc684d53c85023a4d3886a45bf7e28e0db6d466b874c612df166a46445ca704db624d0bfe75ce97dae0a71cb6936dcc6a13a894e489469424f5ce96c1be363116f7f6cba71128c1319be3449853c6b6ec9ae6f8db6a335e31124adedb6c4989d31840957185ff3ae25b705a1e49bd35570224f845125d28e97c9c43a93d7,0xdfe39a4b880a5bbffa20cba07f74f51c81076da12e11cf735c40412b7d086a9eefc910c785494e4f39d33852ec528e21066d6010e401ab08214ec64f3fb871884116b3a5c43102b874a4725c338e494f39156fa466ec803561119f68e4b88029e1098cd724431cf50f44de81d33a3065c93dc0bec8f4128e204239ee1847119f,0x319ca72e74de0f7016748ac49853d64f92f05924052c57ba9f94f729a6844bbe0497014b4a7c7e9c18ae1fd304e2d3ee05fe764b78200a5894f92e0feea96dff4a9a6b7d8c19709031ccef58d775bc8b5212c5b162bbf063380c6f2bbb1893bc05de8779a51c0cca3a4b1f9f009c392e8da9bbe3046fe7a2e83397935c65d2bc,0xfd31801b3ee6abe9af1fa709f2bf0d85bb2b47789cb94ac9202962bdd3dbf0d0ff93a89f7e9a89063dccdfced789c588a699494f8ef1992e4ea4d7bb2909625f5684572a3b3b1d3b8dedc6ac6446a3a4bc61fab027b95c0c1c3be2068dfc1253eea016749ee4e9cde5030309f355f16b581337f4bd7817f8ae2c27d32bbb0dfe,0x27dd47be8a694a55bf99aa4a92f387ebc93eef94da]) (by decide+kernel)
def stopd7_141:=stops 40 [0x1088447e3193fd607e51c58f76b721a6c961a151a0b0a066c7fac066b3f75b96043e7708e99051a286a4084823b01f46874684133fc23a8b0220b4a901d4454a3f059b377d3846d9b8b5d93a55d901b60d5693377af08da7e2d74bd2ae4006aabf]
set_option maxHeartbeats 0 in
theorem stopl7_141:stopL7 stopd7_141:=stopg7 (stoph 441 1251 [0xef40a2d6128b3946240719280ab16e12cb19d4068960fe1925973271df11c0e5c0ae3cb2de4e0612e2108960fdf94629596b03facb39658cce9d4b2be058bb0ef4334211c0c960fdb8ffc63a2cad9c66bbc41457c0a519962dd18cd46068e7192015c66ba2929fcef00d12c1fb31471239a974a7b02255844b11e83c061fe324,0xbca2fe13dfec1427ced5d7c00b7957ac3bf66b572b088f528cd67b01159872b93a50209d184e9c274613a37a0a1064f11056cb30618e7b517738cd1250b847375c769471060acbf8d714f5173087d9ce3b55c108290a8b3840fe58df07efc0945eafc59737bc3596b4b14e8b2f610847032583f8e18c7565dc22c5d8ff89659c,0x9b37bd52fca5c6507328319382c25eb0fe78dd660caea659af462a5d941bc202de53df0a7b655df2971bde2b8cd650a626472cd19667cae9e1042e8a0d608e3b426a192e4dec560ad620b35659a72ba5952dca0ce21ef09d586bd17e275e59a309d781667c275e0599b2598b2ccb9664c9e2cc79662caec657472016f2af5952,0x2cc9859bb0b31e8c5ac509f0aeb6054c3283b8073c855e34b75000ca13e1056c95d5c8518b36e5]) (by decide+kernel)
def stopd7_142:=stops 40 [0x6e58c7469b52c342b1d05854b0336cfe05690294ed156902741b4a146c221602d502af0885817747ef5e3174fe04a9799850cbe9d99753d7af143a7f0234bca329f996d09c29b8aa42201ca4b010a8fdebc1869f895d2f0dda07253b0b2a0aed0886835b08bf]
set_option maxHeartbeats 0 in
theorem stopl7_142:stopL7 stopd7_142:=stopg7 (stoph 283 1263 [0xfd566baa75ada8cf8d754e74b519b19c78d754e328cb8f45c21e858ea2c69c654df28c99531d1face987f4cb39e18e2a6d9463c387e2fd672c4c1e274f24f1671cb3865473290f966fc385e54d72a399487ca31626d7084d561c232109ea9a6151870e079533d6d460c6bfa89663da1204900ab32e59930bda963196d0a70490,0x28e19281d5fa4318415f00b7967cc973e4b9b02cf79542ca37e4b8f7a25718016f20ad967ac9406550728dd9532cdf8c712a0cb3ce59e34b59df20ab877aa81a5a8db9316de8989e1055c0039e1d4f054ff7351b30ef54fb4b51af1aea9ee96a3561deb3b6b6b3ae3a931aea9e6b6a34e3c977a8f0ac751e35d3c153bca3464c,0x7b059f32cf393822b052b15a072d018ce0caa3651e3130b84f3c2a9b847d4c27ae574b2cff84f5c2ce7859fb09eb967dc27964f04f04f51d34624ac36f7dc6213c05382a39e261308560f7a3f0e109eaa2651c7267efb1d550f]) (by decide+kernel)
def stopd7_143:=stops 16 [0x40e440dc40d440cc40c440bc06b68e9481687f68c07ba960c659fbc581f963c58dbee08bf]
set_option maxHeartbeats 0 in
theorem stopl7_143:stopL7 stopd7_143:=stopg7 (stoph 153 5587 [0x689687cb41e4f05c54b4365a0b2d159689cb446493cf6b30644b700e7a5abed1de46355a6ad0fa58b436415b2cc1a630073c9685cb426231a5bb455a6abed059eb0c712b261b0febade213e312aec632fb8c598300b788c6ab4d4b41e2d9a9682c11c56b3fe167ed2aebe59f327005bcb3a659cb1e841b48c6ab4d4e2f602de9,0x470433704e8866b08e0bb74e20fe32dc447a714b8318287589cf2d0ee30559]) (by decide+kernel)
def stop_d_7:=(((((((stopd7_0++stopd7_1)++(stopd7_2++stopd7_3))++((stopd7_4++stopd7_5)++(stopd7_6++(stopd7_7++stopd7_8))))++(((stopd7_9++stopd7_10)++(stopd7_11++stopd7_12))++((stopd7_13++stopd7_14)++(stopd7_15++(stopd7_16++stopd7_17)))))++((((stopd7_18++stopd7_19)++(stopd7_20++stopd7_21))++((stopd7_22++stopd7_23)++(stopd7_24++(stopd7_25++stopd7_26))))++(((stopd7_27++stopd7_28)++(stopd7_29++stopd7_30))++((stopd7_31++stopd7_32)++(stopd7_33++(stopd7_34++stopd7_35))))))++(((((stopd7_36++stopd7_37)++(stopd7_38++stopd7_39))++((stopd7_40++stopd7_41)++(stopd7_42++(stopd7_43++stopd7_44))))++(((stopd7_45++stopd7_46)++(stopd7_47++stopd7_48))++((stopd7_49++stopd7_50)++(stopd7_51++(stopd7_52++stopd7_53)))))++((((stopd7_54++stopd7_55)++(stopd7_56++stopd7_57))++((stopd7_58++stopd7_59)++(stopd7_60++(stopd7_61++stopd7_62))))++(((stopd7_63++stopd7_64)++(stopd7_65++stopd7_66))++((stopd7_67++stopd7_68)++(stopd7_69++(stopd7_70++stopd7_71)))))))++((((((stopd7_72++stopd7_73)++(stopd7_74++stopd7_75))++((stopd7_76++stopd7_77)++(stopd7_78++(stopd7_79++stopd7_80))))++(((stopd7_81++stopd7_82)++(stopd7_83++stopd7_84))++((stopd7_85++stopd7_86)++(stopd7_87++(stopd7_88++stopd7_89)))))++((((stopd7_90++stopd7_91)++(stopd7_92++stopd7_93))++((stopd7_94++stopd7_95)++(stopd7_96++(stopd7_97++stopd7_98))))++(((stopd7_99++stopd7_100)++(stopd7_101++stopd7_102))++((stopd7_103++stopd7_104)++(stopd7_105++(stopd7_106++stopd7_107))))))++(((((stopd7_108++stopd7_109)++(stopd7_110++stopd7_111))++((stopd7_112++stopd7_113)++(stopd7_114++(stopd7_115++stopd7_116))))++(((stopd7_117++stopd7_118)++(stopd7_119++stopd7_120))++((stopd7_121++stopd7_122)++(stopd7_123++(stopd7_124++stopd7_125)))))++((((stopd7_126++stopd7_127)++(stopd7_128++stopd7_129))++((stopd7_130++stopd7_131)++(stopd7_132++(stopd7_133++stopd7_134))))++(((stopd7_135++stopd7_136)++(stopd7_137++stopd7_138))++((stopd7_139++stopd7_140)++(stopd7_141++(stopd7_142++stopd7_143))))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA (LA (LA stopl7_0 stopl7_1) (LA stopl7_2 stopl7_3)) (LA (LA stopl7_4 stopl7_5) (LA stopl7_6 (LA stopl7_7 stopl7_8)))) (LA (LA (LA stopl7_9 stopl7_10) (LA stopl7_11 stopl7_12)) (LA (LA stopl7_13 stopl7_14) (LA stopl7_15 (LA stopl7_16 stopl7_17))))) (LA (LA (LA (LA stopl7_18 stopl7_19) (LA stopl7_20 stopl7_21)) (LA (LA stopl7_22 stopl7_23) (LA stopl7_24 (LA stopl7_25 stopl7_26)))) (LA (LA (LA stopl7_27 stopl7_28) (LA stopl7_29 stopl7_30)) (LA (LA stopl7_31 stopl7_32) (LA stopl7_33 (LA stopl7_34 stopl7_35)))))) (LA (LA (LA (LA (LA stopl7_36 stopl7_37) (LA stopl7_38 stopl7_39)) (LA (LA stopl7_40 stopl7_41) (LA stopl7_42 (LA stopl7_43 stopl7_44)))) (LA (LA (LA stopl7_45 stopl7_46) (LA stopl7_47 stopl7_48)) (LA (LA stopl7_49 stopl7_50) (LA stopl7_51 (LA stopl7_52 stopl7_53))))) (LA (LA (LA (LA stopl7_54 stopl7_55) (LA stopl7_56 stopl7_57)) (LA (LA stopl7_58 stopl7_59) (LA stopl7_60 (LA stopl7_61 stopl7_62)))) (LA (LA (LA stopl7_63 stopl7_64) (LA stopl7_65 stopl7_66)) (LA (LA stopl7_67 stopl7_68) (LA stopl7_69 (LA stopl7_70 stopl7_71))))))) (LA (LA (LA (LA (LA (LA stopl7_72 stopl7_73) (LA stopl7_74 stopl7_75)) (LA (LA stopl7_76 stopl7_77) (LA stopl7_78 (LA stopl7_79 stopl7_80)))) (LA (LA (LA stopl7_81 stopl7_82) (LA stopl7_83 stopl7_84)) (LA (LA stopl7_85 stopl7_86) (LA stopl7_87 (LA stopl7_88 stopl7_89))))) (LA (LA (LA (LA stopl7_90 stopl7_91) (LA stopl7_92 stopl7_93)) (LA (LA stopl7_94 stopl7_95) (LA stopl7_96 (LA stopl7_97 stopl7_98)))) (LA (LA (LA stopl7_99 stopl7_100) (LA stopl7_101 stopl7_102)) (LA (LA stopl7_103 stopl7_104) (LA stopl7_105 (LA stopl7_106 stopl7_107)))))) (LA (LA (LA (LA (LA stopl7_108 stopl7_109) (LA stopl7_110 stopl7_111)) (LA (LA stopl7_112 stopl7_113) (LA stopl7_114 (LA stopl7_115 stopl7_116)))) (LA (LA (LA stopl7_117 stopl7_118) (LA stopl7_119 stopl7_120)) (LA (LA stopl7_121 stopl7_122) (LA stopl7_123 (LA stopl7_124 stopl7_125))))) (LA (LA (LA (LA stopl7_126 stopl7_127) (LA stopl7_128 stopl7_129)) (LA (LA stopl7_130 stopl7_131) (LA stopl7_132 (LA stopl7_133 stopl7_134)))) (LA (LA (LA stopl7_135 stopl7_136) (LA stopl7_137 stopl7_138)) (LA (LA stopl7_139 stopl7_140) (LA stopl7_141 (LA stopl7_142 stopl7_143))))))))
def stop_x_7:=toC256 stop_d_7
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 147 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nx:=stop_x_7) hs stop_cfg stop_l_7 rfl h
def stopd8_0:=stops 40 [0xa54048511b20c43cbf824517212478bdd6274397d1c480be80ca809981ff803357f088f7e012f21a444859014a8090a2364188797f048a2e4245e1e2f667308e50213017103857f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 1011 150 [0x2279c62108420deb947324522b18e2104710841b8f951fce436982ea44c5273242382c102631c362ea494c5299cc4c2382c06424e386c42f2a3f9a611c360bca8fe699ec8244fa11c169386c5c43d12a4660cc60bfa2a44c251b2131818b104105e46633c916a0b9b1522624ce62611c160ba198a4f419245cd8ca77cd328e1b,0x52eab5a829e5436443413e6082a51c43377503e8866dbe07162106e3c3e0847a7105bb339c9215a20383218841b8c47a209241b6305884105396e21021b058a60a2df205b1fcd4b250d65bb6ca4aa72a76a1b9415475199eaea8eedaadea121b97550bc3869c3f58c4eea1bd0b10842106f5c88169c428c42106d38320b998e,0xea494c529a1324494fc2459cc67b20c5131427f5eb22e329df3a67b212d1c46ba263c42106c539c5e64ea8eaaaa7b02a27c7a9ae6bb7ca14aa604a36532952f50cfd652d57d64f5d5663060564d477eb8471131e128ad4146ea1b48aa8942da9ae23d4dea1b22da9c7d508b6c622a847113cc42106e3c63889e61218aa0aa1aa,0x127e49232a6b36a989a6264922621298cf2817a9b9b6272a92a7a1ccd917524a6294d3f14dbf89224a7e336fcf3c88bb60a99b13f29595d5043b1b22f28dc537290aabaa64a9cfca8c1684c26326308b68ba7f248b4d34cdd44fc379ea62924644d31324949a42a31942668cd520fd54db40b892283d295232120935319eca62,0x8213182228e5b8a60a2dff71b642a62a4ab2a934ed5355a55ad5d565fd48b54fd395506a54b75f79d7a553b8f9aca617fba8792d91aa0aafabaa82e3d4b15f4e35761bfed54a7f25b6eaa67faa9ae497284fc908e48205a98cf538329818aa7a83fad0ad9a9a6a89b7227ec6a67a7bea6b91d945b24134e10a9251c8f5a15263,0x16f93ef189fc8abb516fc8205]) (by decide+kernel)
def stopd8_1:=stops 40 [0x70f550d421c1c0a3410480e201a3838156838d0066afe111efc025e4348890b20295012fe810a20c5dce22e4056a123ffb3c5dc66204ca08aa030a07be00cd5fc223df804bc8691113a2cff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 1121 375 [0xf6823bc9f6eb8471129f8489c5417f5925d49133ec3b508d7df511d6be8827dc22da1ef18f6b2ab19d6bfea118d8c44db2539227e089b6120e6b1ab1eb28cf922df5f35219a43b63104fba76cf545951ad61d506e93f0160e6a9b6be842b449f89d761ff7407149220f82279d3f8c51884fecd5a396e4fb880e12984c623d901,0x169b926f4b7b44433a719426688573cde21021b0d6e692283c4437196724c67a28420dc608606f575a4a94d313104dfc13605a49bd2b8d4338ce50bd539e6f109d1379ead36547f34d2386c2388cfc6235d129f848852252b6d1d63569d7557f54f495689e6ba2b5125531556da72ebeadeadfe1d667d705672d75d7cd4f4248,0xe513189bd69b8627a67f06a338d1433a4331965cf93b50d9a6c9bc92534c4d0b251d1e2a198c734de0a414a25d1255cf62db26f8c98c0f8a4b15563c360bc8225d098c47b32c2444bb258c418896b1e1b26da714621080c26310a5d4e4a17b6c6315392378d10d5982f186c243946e29e9533d4c5226eca91319e45271c51899,0x37ab50444cb0910a5d44cb2b537547509488158d5975a358c412ec88121a81947150a8cd389d4178a490c0dc10a5d8c12153f5048795275598da3497441784869364d047b32c10644238a4670406e3318cc14e818b4c433ba4978a62a66a6eb2a305c357504efb36951cd7d8d58f51de6565325d438ef97ca626ecb6a8291319,0x98984a62691c163b4d10f53ed3166261ea685be6c8b589b1d26ce792ee539231c98c4c436cd250b5ca8fe69c61b93d9106f8c420411de0e8488532fcb2ccd52d56d68d4f6e544f1dece23557535656d504929c10e1d49f7c19d53d09b1519e4a9ae7beef8c49de6ea8aa484a7e9a4a37d0ef895112ebe88520e8208e26a8231c,0x4c62258480bb1128821bae40f10bb829a05cf531314a751c8c5a2c919197edabda41bf318cdda3a8f6b64919d60bc89b1f66ce7ca725382ec799b24a3dd724bb4cf47a9a4bb94e49471310a4943c6dd6]) (by decide+kernel)
def stopd8_2:=stops 40 [0x324206910055a340972203994684364402e28066afe111efc025e4348890b20295012ff711023fb9446cbfc047f7188797f040aee7117202b5092fef1341ee3852fa1fb016f016b03d57f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 1135 586 [0x3ad1b191dc847101a471309263275a72417271cb28983144835b9a49c704105c9d68d8ca77ce998aad4d4e4d417942f9d34c954178b5134c94c4d32494d318e27852f53d5133abbac4a976a2f29c6260980625956950df24b4c977299ecc67a98269a69a69909364521bd2244cf45243798b801a1e8967919905b43608ff37d1,0x866a73ed512c49e5b19433538ee534ca05a9c9a82e7a4f2d4c94c49a62631ca9da29fd592688ac4d314a7aa99ada31c40999be2d1bd03ae6b6c8ee42389c543789c6138d08e6b10844ced9249092341232a9fab18220632626a71dc92ed325e6afa8484704b5496482d8c10d82f20858493193acf4194e2164aa241af4d25639,0xcd6404df2342b5ea02faeed71576d775530bdc26bbe41348d6a24dbe94ed2ddaee5d35998ed321a69b644c9132db3acd5687921a5f29a78ea46b42534d325dcdba82e42b41313053246395fb458aab56a5b4634560321aaceb8355344b4485e9bf199fbb2f9b18b51bd1eeba25b31824b0de8584b35638a327b6eb2886c84822,0x4d8a8eafab2ea10cd1114ed0ad6fa33389a1ba1fd0ef893162937098c40ec94dd91a9daa7aaeab8ac5ad8a8900d0175db5eb4976942d0a7685e34cc6b3371bce5b0e49191fddbbfc51324115bb65480cfbac437c91fd32b16a14956437acaa259b889568811484d34161a62594338feeeac6ce94b54ed5455a55ad5ed61d63d5,0x6a992eb4eb56b5aa129dcaebaefaf4af8afdaca60fff6a42348a6a23da12ad91def7b7df2f9a194df4349a703494c1fce16872b443b9a7f34415a6bcf0d1de11c44bb1855cd60d492a54908f6931853b4af688f4331b23fa70ea683f847295511cd1160d08e261212eca3898c6ae2b36b3aa4a221a50340b6698ad10723647f0,0x336e0cd48e210837acbc5a9a6a52957925256d329b80b13112c9246391a1497cb4dc9152af2731308e1b8c60b8cc193d10326c5c42191315739c886d099b82b8b826991e2f227ce4d626c42e88f049a61ba57917907f9d5c55259e9b8d199f6d5ef8897648483fa70cd4fd56558566570549c69e9b4d13cf969ef86aa82ab6ac,0x129bbe2134d392a6a4a46ac2aceb02a1e5563e0abaccdb21b9298ba9935977e72c6ca4486e8964c163131187355e5304d3525a082c94489c64926e48caba629a0df19fb927d1312f7682ed32632490529]) (by decide+kernel)
def stopd8_3:=stops 40 [0x4407eafef7e013e21a5fd12de597f7ef0480d54b8881028a851012a8d92020c4040a0245033a871172124789a0880a3d1c2026d4683fa4404de8e10044a38401c28d076c82327f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 1184 892 [0x24477d1bd261b04e21be8a6995fe11a934d35e8af4abcf6ebeaa196f9d7e44c655d0a6266e9a235b3b9b65df8d5259d07a15c666a0d94032e467f4dc079dbfe86edab8669cd194c56d8d014c4e71b2afacb57a9a55ad4dcb6735794d34d314a69a69929a647d30f2ef898cb39ceda52a56ba5b6535c1b29b3a69305e439b4ddf,0x8f2a42b5462351a9337915e31314cf4e99a260d2a7dac62b9d23633d92502e264a612840455b557ed504c19575e95221a9c305a9928937254ab89a64a69893522ba6121f379e19aa319d5c53bf7eb82bc33631981f0209b26ece890f9b57e11b29846a4ab6ab6ea207ca76ab88ef9c0b40de51eab92a7d4c949c56ebe1f16d0f,0xa47896fcffaf5f49d689ac01dc6cfd68c7c89f7f966329bb9252a1b9bf451794e3255e7d3f5a29a62540b3526143737e48f172dfefe2d7d22da005e35ffcd12253b6ae6cf66c7ca6ee982c288534c43737e30ee6c896fb3735e7fea26bfc5a6c571709242411ccfb518e2108366f29a6992cc7641717579f5aca62b8ec92a0a0,0x416927249455b32834dd34c410edf4c968ea61ba69dc4c9572512cd269de5318a48237f29c937f4b9684705a69802260dc967221d905ce15f4b369fed419b298ae3a9a608cfcd4ad686f3e5a20b5889928e769b87fcd1338e2409a0a25854b51ead08e7f8d37094eca23157994ed12648992ae129c4ae250b53929a64aa6aa8a,0xa9ab5426a94d545aab343fd6d579aee9a60540b3981518b503737c3add5917e554ee22ed91225a48b59948d295a1a6d15747a01ee77e656a5ed2f52da1fe56c6485ab55ce36ac725314d41981e1b8513659c2d4c1a0829a69dc4c9574c926324240a6686ab4491a6e9c913102225869b44d5c25362e0a8ce57e7a67b437a3ad0,0x4dc8507137d4b1b43355069badad570f813d97a68efc600bd9dd37747ea01ee012a9a59359988d315abd15d056f3d0ad53da196f9c898cb3426eb2266e98910d3a5b23be7db403dc29a69a698f148d4e54fd5355655d560d534e856bd6dd76d53f95440364229a49349b693ad2e1a5cb4c6686fb4e069e98cd77d206cd6d499,0xc62295a5735162d919fbe26db43ddbe88cb5416898220a5daab356368ef5e9ac0355f5c0a1cc6b494c1155b56156437e4373bd75e4901793df02dda5f3447a220d13151cd05700a0d18a6a84071355d0f6cc7254d53168ac8a4370946c898ad0412dda6eb4429a200a18544b415c027f09a626a8a0d556ae9a83d2a433504db4,0x249d42954f3b54956b5040cd681e1c0d3a9bea50d112264ab8ff1046aee099fab0a8322ba61c4d1481a03fe8b653b53f55d5795b35bd5d95e754d3f55080691ad27db29]) (by decide+kernel)
def stopd8_4:=stops 40 [0x8340e0a0805192111c83028d1a07990614cafefeddfdfec3285fda7cbd884cff0c293ebdf84407eafe013f04b7dc440851012a8d920202450e22e4789a2b240ec03b423dc098c148c019a7f9008bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 1191 1230 [0x8ef196d5bfe86c770c00f7092324bba0df19a942f465d51893ba4710841bd676cd010712a46501a77118c17198327a20640099c6c5c64af6a24c1b5936304e67be291dd06f2a4255c5355b51d565573d7d54231a13ed2c5a22e9a0ff1077b5016a1adf5286a5ad55db57b56e6af6d62dacc359f6a028b34ad3df33535594f4d3,0x8984290752248f0fb1a8535e71898a4178c925305c0405dd3fedf11d7d0d82093dfc190459202e23d98f43298299f7f08e7bed24175dfdbe1cafa2c3612082f1e492223c3dc6c62905d06ebcc41b769c520b04c1482e8315e683608520e847134c95224c534c9d534d9e46466984a372ef21e5df259d07a8c7704ce4530dfeb3,0xa9e8efbf5c9535cf7c4d34dcb850854954dd4f5534cfd4669aab6a9afa8763504a723d9a75b151df77090a56310eab2c23899231c98c752250b8c90407835ac7a84725322828efee86eabf6719d7d8c42cdc955d64cbcfe3130431afa08a4772210825d2509262ce532286e24df8cc62198a2be8b0dd263b5221482e225afa00,0x45fa263e1229a69a69a6982e26992989929311544913134c4c94c44005dc2e5aa320c91f26b426c1742118e5b802ee9194d314d34d1c94c914f0c6a64b4cf417142862a8aa0caa39aa4204af0a8d53d0c55cf5041fe24e4a7c6214483c113c8d5f4e39227a7240ca1224112a3189e650ad4fd50bea36a8baa8bb18812adef8c5,0x98c4bb06807d92388420deb0a368097a4efe17e47e53003ec291d928ea9bac52956a44349d68ca6092ea673d0ad1a81824c7e4179003ec9a69a69a69a69a69a698988174d33602ee522629399211c16371c104408a4660c9b17194d34d34d34d32534ec544d313134d34d313017746aa69a60b892b1c170012d247c9ad062e1b,0xf70e58f8ec7482696cd194ccb68a69aa19b43b498ff3c148d55557d7dd48b6fca95ed0e5834b66bbe633412fc04dd213aca9522e33cf2efcc7c90518e93258ce954e2263e8012f0a698972d00fb264bb4d1e135739aea6ca93cd127dbafc06807d8b46817e331f4d48ba9e7900fb4a913065df3ca10cfd88097a6319cbb4c98c,0x134d314b1fa71b4eb53d62d48e6984d45f8801ee8c77c52214d1b2d013726af273c7c76e912d08a697ad0f97cd8faf9acd2fd0ef8324f3a1712404dc3bf1f27bf925f801ee005ec0991f90df915c00]) (by decide+kernel)
def stopd8_5:=stops 40 [0x7eafef7e012f27c40c6a1a444bfbef964052afefbe0901aa97110205150a202551b240418815343c80814048a06750e22e4056a124789a0830c151c0c0854683d64182b680837f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 1344 1579 [0x77520ba69a1cd939d955bd61563d4bd697cd431a86b4f7d3263f20bc85f8817914923282b511f92508428b6a3da85a3410368a65fa680345224e711d59b9acaae4a960d315a58b4e46a395a7837df3fda2263e48a64f3a1744fbe5fa64a69a64a69a6271f958e5b8294899e59801ee23e09dfa95b533497d513428c10d801ee1,0xb7c9fe47de8d35a007700bb81724bf25131f09194d6396e9434172df3bf23eee69ad09b05c41304b7c5723e6b400ee360ba2fc4c49848089a60a2fc1260b8318cee269ad0a05c130d8929c43b2e06847981092388420d89211c44c7c520ba8c74b79a11de041b04c064f2a8c675aba6a0998d40da7be4c7c24534d3451a7be9a,0x1dca63758083965688bf9526fc7c174020e4d182d14f3ba10ae2d5bac9244211d4d435a069a4c951f4c914cefe17e4fb29a69a6008391be02f31fe7529a02b60575273a71f8c34da1ecd489a92e6ebafa8ed94c8f93e8020e04c151bf1b299ce66b4f0681920a319abe5a8da71131f24244938e28c157b351b10842194e32dc,0x3ec15f9be4eb5de6ed37a0e66ebe7425a25cd56da96868605fa98f9da83ce6d3496001f62538a31d3366884363131264c7d0025e127bf925fa647d34c00fb028c6fc4779534d607e354d68ca67a96a007d898fc82e7a7134108a6bb9334d369ce0803ec02e7c351b681ca69a69847cdf595a86704826b3c79b18783444daa034,0x128d295acc4bc697ad4eeb9c8fbbe11ee419a5e94b5406a9cd5fda1d8c6814bbd8c49b46d0bc6ad59a94354d6b46d68e17f29adad4a882e9acf546a08d429a93354b681a64a4c98fa6488a498fa699fac6ab24d90530a969a1b4f369f2d455a9d358f685fa64fa4c7c10a668e80d94ce743da9a340e534d38c37d1d5b579cf40,0x27bf925f801ee031523f21be56b53300f711f1d92d426b30d192534c03dde52152b53154f5595a75ab5d753bd534fc57e54221a8906922d4c946a255b2132d2a1a5a34b869b4d36da753423e1f8d409a8d35226ab4d5f9acc343b52d6c5aefa69a699298a04bf8fa4d5515675715855b558b5937f8543f7ac60b88d2b7d3b9b2,0x6f5a05368fdd86a670ac7f9cf404dc6234d76ab9dcd39e3e3b755968bf35af687dbc6c7fa5fa1df0df9279c1710a6a8c77e3e026e135f56558358d5db51245ab1cb7003dc64b4d9691f445a91b5436af6d6e5a7a9a63be9aa9ea9a611c017b48a6991f3b53d58b5af53d2d1b18cf796847d896a4b59f6925f92877c949802f61,0x157a0ad465b1f1db3ae0d1956b90db7dd56c7c7ef734bf4c941bf220b8036e13279e3e491f2b559579da077b43f9a3cdb5696b1cd79da4885f84a43224c904f1364e74c8fac2d619aefb648fe151d494132bdea48b6425495ed2dda73a4edb4050c190d345a84f169e4d411acd146f1cd94ce72fc23fc9d355a6ae8d5fdad834,0x49b4a06956d2e9a6334cd69249c72dd1ec9cad3b9befa16d1296b33a96a6ed0241ca4b55968ef5a5abb35936b36d1ce6ebbb6d02a31e8a608b4a4ea31acdacc7ead7157a54826c86fa6856e5f34c56cae701747a202d2fc44379a73b4f16ae717be82b5746d09032a6d5c1ac6b5956b90d1d56814fbd92fc8968998d7b9a036e,0x3fc111f92b550030614623b168bf34047fc968aaeaeea57ad9aa67daffa916d0916a6997e]) (by decide+kernel)
def stopd8_6:=stops 40 [0x591f7c1203552e22040a2a1448083102a68790102809140cea2e4056a124789a0ff14e17d69effa0a481e9fddfb7fbdfec148d4c412ca0a2c5234113148d069c52019a7fbdf8608ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 1468 1620 [0x1e187a020e0586d7c28c675734243c0fba9aad3df075bd1f01d6b08e55871bc380e1bff0dad81af30d49823828f47fa25518d53cabdafea0485a8d70d43e549b6944d0d6689c6d02a71eaf7c74bc3a561d670eb1850eaf80f728ff101d2f0e958744c39961c6b0e018f447381ee509d59d60dfb528da7a083ab68fc882fd0ff1,0xdeb0ef3837c778cec4777cb58b3003ec0a1ddb213343bae9685183ba60773c97a91c42106f58ee58771c007d90ee1a3f1076fd5f1dbb03b6e023ac1f6b400fb0ed9876bc0ed5903b4e762106800fb7a8768c0ecf8766c21d971e83b2608e0b10410411d8f0cc11d8b1b1711d87462b75f0760c217075fc3af6075dc0096075cd,0x300f278363c961e47071e433be2277f8ffd11e3f0f1d876fc3c6e0e305f98f1983ea688f17878ac3c4e1e234657c77cc3b4e075cc1c77fd13bf8c7e3be2f41e1f12c786d182e3c2eaff31e1303f5b404dccc4783c3c164ef857d3aed4787c8ffa3c0e0780c8503bfeaf8efd81717d8dfb9a08efb8103be675001f68cf50ef781,0x4739a1ee703f4b45078f678789c3c1e01dab0ebb8107ffa2abe3dc61edf03db643dae421a03da607f88403d9e0788c3c160f47b2c3d8e07b0c3d7e1ebb0f5b8f4441eb30f5799c7aaccc7a9c9df1ea30f4f87a6c3d2e1e9308f4787a2c3d0e1e8308f3f8776c3cf61e770f39879bcce3cd61e670f318f4797c0f2dabe3cae1e5,0xc5e198efb876cc3afe35cf7fd143ed61f6703ec6af9e8faf807d6c3eae258fa987d3c856c7d2cb98b823e8e01f4347e1f43441ecf02078ac3183b5e1d7b23dff4103fcf47cfc02078f8987cec0f9b87ccc0f9781f2b03e4e1f231e8f8f87c6c3e2e07fa1087c4c21f0f0f8587c1c0f81bd1eff03df607bdc3de61083dde1eeb0,0xff303fde1feb087f9c3fc61fdf03e8e07b4c84078cc3c2610edb81d83085c1fdb0feb87f4c3f9e2fa10d1fcb0fe3bf368fe188fd08683e860f1fbf03fd081fbb207edc23f661faf21fab088f47e9c331fa30fcfb5c7e6c1fef83f2e1f9303f1ef63f1f8b0fc387e0c3efe1f7b4b07ddc0fb98e383ce3ede07e76fbe23fc7b3c3,0xfc811c7a57ce7041f1b5be0f2dabe20c47a408610901f880ec406e203302a3feff183fbe8c202f02e0fd19983e2eb7c795c3ca61dc305e30d810158f442027273e568c707e7c081e473b0772c0a30d88f44202304710403eaf8be66900d8171f9b020790ce83b8e047a402e010804c10078200b22007220030fff81ffb0ffb81,0xe4607bacae24106207f467a3d061e3b57cde0f018773c0edd816b8fa0ed440f62be20041c2f91a40ee05c7eac081e7f088f481cc12c206f46203c103cce6620d82081ad5f47a040ce10818c51c1205f02e2040f319084210902d8815c40a68c56ebe0ff3805c1fa777e0f8fadf0797d1e1c67a020409e204b2af80ff185d47fd,0x41ae20d34baf82fcd0fd781f7f0f9399c7bbccc47a2c3d0e1e3f3b8f0da8b6a7001dc008390668eed90edfa30833ce9065bdd6290840418e20c30905fa59ed7c82ec0b8202abe203ba68c47a416e96416620af1dfc8fd7a882ac414e20a3104f8826c412e209310478822c008394b017208757f98ff59076fc6d015b3307dec3,0x4fa0ad0848c20847d5f04846c0b88103d2e111e908b82590898843c4216208f03fe63df6801f63bf91f95f20d3011d600fb03f6eafc1f2b083d267718834007dbd0841c0411604210357c83fc0b8be06fdcd047ecc081e8f3a0800fb467a41f620f71079883bc41d620e710718837c41b60af88ff79066fc2df89a020e3bfc7e,0xf7081b57b8d43f7643e5e1eff0ef8cc013710b782f1ddf03b260e3bfea7085ac42ce411a51c442c605c40f519512d1046c7e204215f0104b85eeb40f040f4f99849ba3110ad8f44855c42a60853d5f214b02e8f40851d2c44286084fd5f213b109b884cc425e04824df9b417415bef3484ac424e3d421e3eb607a6ca8a684998,0xec10db886cc435e21ab10d384859c42be212f10918838c41b6209f040f621a310cf8866c432e206f10318204b0901b880cc4326218f101383901187fededb41f8f0faf87bcc3dae4ef857c218b009b8861c3c0e1dc303b0e0fea06d77c860c42fe217b10bb8051dfe3faf9085910838837c413620d310b9a58712053460bf31f,0x21c30437e216b1099820e724e2b75f0f9c7ffded350ef8810f502007b8486]) (by decide+kernel)
def stopd8_7:=stops 40 [0xd90621e4388b9015a849c2340dd708d149dc2340c54269b8410f833e8fe113e27e590121446c8310e22e4240e9433d8820881f829484808fef7e117f7bf009793e206350d22214ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 1017 1984 [0x887ec10fb8066e690f9887bc0bd43ece2bf373487ac57c86fc436e0879c8084dc41de20a310f180877c8876c409e203b1cd1003826f690eb809f300a194945049d59fe8d8cf4874c439e8fc24ed22b6ea015b8bf9b9a21075abfcc800c7a13de013747fdfc77c9643960871dcc17004dc2cd0f99a4af8275da8f0f91f4efd7fd,0x4fc1087bd223712c88cc445e40db3d20571115973017200f2423e868fc27ec281f130209d46324d6e551effa444e083cd5f203f136b427dc036e2223110f97a837c1110d834110b806dc0bc7f2a8b5f5f1db396fc7c7e6c69e88884d1f91079091058af90e1886ec40169b5a03ed609d47f46cdad0881c247e9081101a3110ff,0x599381a105018510a89e11eb6aa21111f8489dc44e607f913797be44d6f4223f01113821eb2217f100981fe203c1046acc3d1044ceaf84ecd3df223f10bd82263112f91089911f912d8895c44a620f7105790902d8224f044964e5b0c0891c13fef7c1fe4486255198ef915b7535cf7fd1223f01105887dc8485dc4476af888,0x2cc8b6d6f58e26fcde450e41ff22d73c71db7ac708b2c458628e086c171045a64457622cb13fc40c6222cb0459e4456622cb2473bf4850bfc22c71161808afc457622b71159808abc455658e20f22a7222a303fc08a7d183fc41e9c44536f563883c8a5c88a4c7a451e0228b11438043ce6245060d913f8f489ec04306120fb1,0x6608cbcec8cac464e3d232300fe190463e57e6463648e1b2313222f714703c08c5c51c231311778108a9d1888a5c1db0408c3c245de08c2c460eb7918188bfc88aec01ee40845f608bdc45de3bf917988bbc45ae416f6708b1c45d6b7c8acc3be1151bd022e71dfc8b8c17914982283071df4e28c451c14116f86df195fc6214,0x4766f410475e5742106d381803068c108e0007866207f3c5f3df05708eac11d3844746239f11cd88e5c8104239311c783d238b11c3911c188dfc11bd88ddc46e641191848dbc46d6236711b18235f33235b11ab808d4c8dd7a014346091a795c014311a588d1c03f960af4e28c123430467e08cec20fe382bd00a1a308cdc46,0x562427095c4235f0c70908c120f8906c482e241312079384816240704707f7c120181708efdcc8d6c46ae4ee21b023ff2b447f623f70a04f7c447e623ef11f5823e7047c61991c3823df11ed82327047ae23d30479e4479623c7011e191b05723bf21fdb01e4776f7c10a3047f5c3fa603d7be08f55c060c283c414aecc8edc9,0x7a11bf9d92478922c490e2483123f807fbc123d891dc1ec8f3c475e237b11bb93ba08c8dac24733a080f246f12358919c8918c7b08e122f807fac0ae122d93846e68c24571229a3042fa0f10489e66ac23cb7a11b3a3c360ba3d0244b2b2447122184121f9983fce090ecac23c70846c68f0d8486eb612198242f21fe301e048,0x101e124f90493666492e417c24937b8c23db]) (by decide+kernel)
def stopd8_8:=stops 40 [0x813e83b3018b00f9018f0288d90621e3fc13e713d83357f088f7e012f21a444859014a8097f4085177047a12d0bd8ec4034c03bc04bc3c3fbfdc43f844009f10d27e890b202950121470ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 1259 2344 [0xbfe56713243f2df5601ee18d556eb6c56cd76d5dc79543f9c131eeb50cb699fa8913af046703e400f7294437f1585f9046715b2dab519ab8ec32d889a665914cf221f2cc03dd252a6ea099d4558542df5624d5a9b35377dc57db41b32acc3f8d42b2489d7c884c5b154bf3543816184d38973512cc26de31a8922aecbf5d64cb,0x35000f29ad03fdf42f46ea6b38780c1b3d6bc43fac0132e20da3bc8969ae058e082a2f5539b207d3a88178285eb2847551516556d5ad509d55f548556648ac9a8788535a028608e53ac65d2d433110f01b75784c9882684b956d64d54d681e21df4ce12acb7e4efe7b73b4763a07d47a14ab929a611aa1519a5f00f70792a59b,0x49a9196699319e8a1082386c905226f5e84889ff8405c4a94d31337809470d8007816b6e0ad04101305038de005e4338324fa266f0442106e5d100b269df34d2386e534c94d34d2724149b37ca6993cf29a98db99a27f6100f1edced0100b2160a56a5eaa7340f9a75a953dcf513c1fe882a2f5912554d525b54eea3fa8c6339,0x74a0e370509aad4c1577c0e5e989bb24aacaa146aa44c52896fe2945f1799e99fc1a89ce0b102329b5af5142402089bd3960477b589ba9a8a8a454364b7f134dde69a68170482a243b9b10e71d0407c141e0117102b26a6cf531489ba989a69a94d262a30d8c710a018101b0505850814a5492cc2f5937c6841b90c69a248a0f,0x84ea66a4a3aa42cab6ac4aceac6084bb82a00a1a4e7188aa08d6becda8cc40ac2f054db501370ae17a0dc7c6214c648e8ef94cd44a6ad2a7a4cab357ea007bb9c9744178a4311ec808a63148ce20b86e3066319823b6aa00bd85310cee905d2a2553353558c5cd07668aab6abaa3aafb16b1aa3bc9aca72ea35cdd21a280e102,0xb1486b05c638a054f45b6a00c190ef074904291215e666a92abeafea7b6aa27eca83fc77b388d55d4b594124828a825b5e66bbdabfa936be84d7a8cf25479e538c74102f050b859abdaa7be6bbbe3127799a9fa9220d826fe877b1a89cd5dd4935f41094e4bb92a7be8169ea2755915a5519acb5006dc89e6128360852ea279,0xc57d45555505c43d12a466062bea05c644d34d264a1518ca1331a28b0a46a5aa7aa1b0c215b628aa8a8ba92530653044d3b167319eca6fe9cc295abb0d814a861ea8022e174e261a8c231a93b9106e75c88114e49ecdb77193ae425263bc8b044db10ee20dceb945b2425349c9065d947275a9130645cb4d3118e0a3624ab911,0x260a19fddddb728ccf4cd4774554754d1d652cab4a86b0b06beaa617879243975593d904c9240]) (by decide+kernel)
def stopd8_9:=stops 40 [0x1a040814019abf8447bf009790d22242c80a5404bfdc4408fee511b2ff0177188797f38929e2f667f01e303b7052b104301bd03b5012503010066afe111efc025e4348890b2029413eff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 1043 2593 [0xf5b3535edf255b66ea98892beacaaeacc63311ad434e5e2d6654325b56b23be75c23824bbf70cd4d7043f5f53d54d49518985490a35909f704101caa6a8cd7545a26d84fb8c71136d1aaa4a896556d49108265e5d53b7e511ea1a8cd556303ebdd9c0f22064587c7651c0c9f7101e6311e889d76e5be4fbc63b063408a6303b7,0x7094d34d3279c86e4521bd2244c10436bd3710f124548cf554dc8bd1903c42ee0a68173d52262904908e0a1908e2e7370a1f03779025b8518a41c55911b1925da67a1b9524a637f94ce699c71d92008b85739b850d81bac812cc0792a4f42fd5340ba36328df9d3140b49eca711eaeaa70311ae897736d3846b6cd54f56d44f6,0x4ee54939e0479b5a05e890b3f426fa75025b0fa85e410ca3821bc5d892388420deb910ec499b188421083671c19279ca46df282f27a0089a47729c44f31092388420deb94732426305a104710841b4e3b5226290494c98c942d1ce4788198288c0de644aa5eab6b182e08486f36321b279c86f943565594ef9c86e4f6633d4c7,0xb8288d049d61b8c47a20932e11c772086337f510810d8ec53050cf2eed497ca52a72a7ea8ea1ad9d4558552372865730397d3ed19bf0a07840dd22e1c760a27037b812fc059e6157754febecfad5abb833bf5c155249200ee373cc2fc750e04be924393f579504d325dc9aa82edea0a44c52890b54e54238b9cdc12ec0165830,0x3081d828ac0df604c308169a8d633dc15489531acb54266b5d79a1dfe2a6b81318238897615a9aaa0aa96750d84883eac3a8ccf6e5506e5d39a6a4b847058a35410cf55444f309106dd8c7113cc2d5395252facdad9a839eba2a8372e09f3e2a1ab5a82283523d7d19e7a8b52e94568206e837182ec107652a208552ed59864c,0x12283c4416cf2ce7d24378b92a534c4cdf1884338ce50bd76759bc1758e2b4d44bb2506c5384abccc55555f54f74544feb5561adfc9d43354d29a8699553976956f54eeb12a124a710ad74efe794c97141]) (by decide+kernel)
def stopd8_10:=stops 40 [0x28a851012a8d92020c4040afe71251f64853686830d057492384811a851f0d042c92032c09243d1a05b925fdc24fd6932fe135249f419abf8447bf009790d22242c80a5404bf9206caf63b902bf7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 1362 2759 [0xa579696088af1c9c4095e1a304aefd18221db72bbb15db8433bb2c2b9315c7841c4adbc15adbd2b2b159393b8814aecc575e2bab17870ae9c215d18ae7c57362b973a8ae4c571e10fc302b8b22b4702022e2b870b9e95c18adfc22b7b056ee2b733a56de456d60ad9c56c6115af85856b64e0c6088674e256ae42672e759bc17,0x7058262ba30160784ad9c7a058162b3f02efd708e33960380b00c9c2bff0846b95bf8415b1bd108afec0e8215cf9382cacec0882bf74b0afcc08457de75057d696057ce2b9b080addc56be2b4f159ba31015f19d2bdf12cae5d181f42fd2b330cc4070af6c20f82115eb9d8c75069056e60acbcccb70af4ce880e22bcf2b7047,0x96378b1ad19e8ce390b8145e2c671631a3420d8962f8b16c0b858ae004b0005e2c530ae1d6f391e207e35818265842e1b0466851ad08b8805162782c4b16238b10c22c3f161d8b0dc730b0cc585e08e0b431c4585602c271611812c1f004ce1736208104d7074422c1b4b2bdf4b2bbb15d38adac7a568613cd7672595db9d2c1,0x62cf716798b3bc59d603c327e16738b38c59be2cdb02e6d166b82cd316678b32c2b2cc716618b2fc059762cb746062cb2cc27e57162caf16558b29c594605cb27c5936362b2c9728f1735a0c132c6c171459260b23c5916116438b20c28b1fc58f6000f058ee10b1cc800bce3b61c6d78d19cb09f8643828cc0e061710009619,0x16c38b60c16bfa30b5ec16bb9d96b9a30b5bc16b593890885dcb59c909008b8da0319cf1b8145e02d6367826980b5c258e062c0117461b56844086b4182678b26c58a62c1f01b2d5f16ad8b55c5aa62d4f16a58b51c5a862d3f169d8b4dc5a662d2f16958b49c5a462d1f168d8b45c5a262d0f22d0b4c7122d0716818b3fc59f,0xcee0c622def16f5840b88bfe5bce2de316e38365b0cb28c5846145bbe0b76c5bae1596e980b73d1818b2dcb0cc0b71c5b8619cb6fc6c570db79e3c410c6b0c135c5b762db702e23620318211c110c369c2c9f04710b10045c1c6d368b6cc16d78b6ac5b4e1bf96d18b67c5b367625b2e2d932d6dfd996c7a33d2d8b06a31982e,0xc8dfe17238b90c06c0f8594e2c277396f8cc77043360b9e8a8f0b8fde84706340ae196f3c788258d72c43c2e3b08971b91bc4b8cc5c5e365c562e272175e885c466741e82e1f5ff2e1b0ce305cb85c17098b83c1705bd19c2e075ff960236ffa11c376eff86e335434d5e825c062ff8823828dc4b10b7fd6f85bf66616fb8b7c,0x76382ec3175fb9975d82eb72ff06305cbacc5d5e2eab17538518a30b90c5bc64e16558d97518ba7c174d8ba5c5d262e8f05d162e8717418b9fc5cf60b9dc31882e7305cbe0da0fa4e2b61869bfc413c1476004db73816d84173799d332e6b1b05d6ff141f0b63c5cce043772e634622e5f08b96c9c19c70972b8b94c5c9e0b92,0x298d621802ee8c1710022e1dcbc8c6c44e65e3e12f1b178b8d897898b7d17878bc2cee025e0ebfe17818bbfc28bbec2e022e4177baff9775908bbcc5cbe2dcb0102d2d6b06165985c142ff0bbbc5dd6106c45c8e2de70026f8b2bc58ae2c2b02085fe938ac0bb9c99f32ee306cbb7c7a5db62ed702e7a5da62ecf0a305c2ecb1,0x4360b2d170025e1040089905ec66618022e0418c2d7b08365ebe045eb605c2d13065eae0bd4c5dee165cee2e07021bcb5dc0e0e04e3168782c730083815a0bd3dcc11085182e1b0bd2c6b04243b8822012d7308360ba70b42c1a2f4705e862f3f179d8565e6e2f33179780bcac5e4e8c0c5975f8b9cc09b2d6f02b85dbce4788,0x147128c14e20d97c79385a460c409254d5683796bf84139c5a3e0b1dc01f60df08e0b102e05b1e2f8b06c335ac70b46c17c38be0c22f7f17bd877105e30d817bb84bdcc5ede045dcbdac92b108b86d0b565ece8cf]) (by decide+kernel)
def stopd8_11:=stops 40 [0x27e69012df7110214404aa364800ad482480df8158810b82405da3f844003d74fe08e208a08920511b0f5d09c600cd5fdefc2203f57f7bf00bfde5bfe2fefde697f44b7965fdfbc1203552e22024ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 1379 2889 [0xd062e4b170b916f58b73c1d7a17df85cd96e7b9a0ad2d93179a034674c3b882b8beec071f813ac05be93d55b577e0543813990bfd17db82385cfe2e1327275c6086c1708e28c6620045c80f04003b8b61c1200258becc5f5e4ee21b02fab06197d3917d19dcbe7c17cd8165f2e0105c49c6ada5f26106c0b9ec5c1e02d8304eb,0x38c00c5ffe5fe5ff6772fb717cb8bfdc5fe64e17958bc0c05fde0bfacb4d5ad697778ba9c5c9e8c45bde41fd0bf9c2e5fc6415a5b2e43bc94da71ba034675c5fbe2fdb051f80c13bc05c693d55b58150277097eb8bf4c5f9e2fcb028b7d9817a99dc30d600ee2f27177f877146cbf1c85cbf0c3cf4d5ad697718bb0cccba1c5,0xd2d9f125b630416c60864813dc05d693f55d5014341a813f8c0fc60764606e66021807cbcbc5e0e35545ae6825d568cf4419a5b364125b4660b0304f30173a4fd57560d79c09edcd7f981190b898199dc404c0bc11c665d8e2e8b1e8eea400f77386056661813adf0c08cee603e301b062106e305cf44c05c60264601e300b18,0xac1a8ab5fe60be4e3bc622fcf0a31017498b87c9c9571892ff48e182d8c15c8be6c11a02f3705e1e1423555ae6817598b94c5be65182e282b4b68c29494d3426833b65fe204fb01778fd5d560d45660a65fe605e2fcb0609ee6816ac6fe6096001dc608e3585e662f0b5be1b5cc443a5d962eaf22e8f171f8b86c5ba6402e20c,0x141c05f6093d55f55efc0aeb814384c20c60fe04b7d38601605fe065f46307b000ee30771ad03ae5e7e2f1706d73178cb7c74bb9c097678badc174bbd2dd706c460e6306f082b4b6ac2496de7306b060ce17120503017ba4f557d7df8150283183185385e760bc4c6aab5cd1172b8b7dc82b4b69c09a134677c09fe02f31faba,0xc613cc16c60a6303b1809a3108103c2e9f7a9c90012c3330cb1863877102e1b030c32b30b30217704c2fc617608e185b841b4e4898598c20c60fe303708300f17e9817fc61857830ab18538bd5c8bd0c5e36030a32309f27056bab5ed2e9b467a5bb60309b0612e3093335ae20ad2daf0bbc0c23c611630874633105f052180c,0x61187d837a70c41c061ee7633047a231035b4e0b30ff0187d847a61ee1dce382a401830861d61187987710c36061de108181f9180b8bf5c95a2f47178f909eb6d5b169751a33d2ddf020ed2db3068484f10632050b017f8250558d79c7fc2aa028b061d63083183f8c39c61c630df27986d8c35c61a6030cf2b3998418c1fc60,0x66461d605fe60464069dc46305c6622dc71e82b9b40099c6c5c4313b00258c4dcccc4cc3188df9c00bc0ee20a4b0b88004b0ccc4bd19e8cf3845c4148e37312b46810d887a623e04f013d311b2310f5b130ff0ef28e6bac7102810b88a0f0c49c877031237a81710c47c188d8428310b061ee311706226b69dd02e621e47a621,0x98c38c60c62fe3147018bd86706314621080e1b4ee83935a33d19a33e6031770233ce1dc295c06218b999d07818b79463b826662d61316718b18378ce62bef4778cb6adff42386c770e4e68b3efe62b6f467bc3b8529896218ab918a98314f18a59dc6feccc51d19e98a184020e470d81833d6770291dac313f3a149e070f061,0x604631333b847120411c18c418863ae18e18e9a31d48c73c18e580c71c85c618e18101e0630e316b147109638acc60c1862bef53828dc4c51c0637ed79fb47102637604c6dce89080c6cc2635e1022ccc6ad1a0162b31a74621998bf8f47629c4e821b031a302ea30044c2118cf8038c40b818cd8c65c18c98c63c8318b0a059,0x2798fb85068442518b9d052f8744c64c631e0c5bde8ef315318758c4dc6b8640e3203231cb046a312b4e496d3446833f6118a785fe18ff8c7ec18fb8c7cc63de131c718f58c79c51c0ea4c68cf4568cfb8c78c63be0a5b01f39e98ed8c52c]) (by decide+kernel)
def stopd8_12:=stops 40 [0x9546c901062054d0f202057f947dae827a0a7c343d95c8d03ad209a4ba0968d0605723bfae38bdb8b821a8066afe111efc021a42c8090a2364187f823ce2f631101d5068702451fdefc2203f415aff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 1013 3202 [0xad80c9271c40a3aa26dc8220d86f16a44c525b242382a4a4aa1b3b5194c146080b245cf6490e968989a91314936c4d38858a56d205246c6330da44963e6d805917245078882a59a06d914fa31c160bc92ed33d0d893245e0a21a4212173890d4f41956dd5cd44294e4a7881428e504078227882bea724639227a72451922018c,0xf3b591638d95553d0648968ef6b5d718e486aa4a72411ae82a213d7d8c98c44db090b5632501daa4aabaa5fe9c419a11cc51a09eaa5a9e81afa92cc43b88917216e08f5496db0530516fb32dd15dc05803b88d413c39a333153f541512d7d0ad6bb86d426a50d90bd4543ca730d6847106f5352413d645c881611c943b5319e8,0xdb8a2df53ffd8c962c2382e83d12094d68cc1b91a6c5c50ac9f63258b9064dc82b22cb7391e20e63592c1205e7d1134c4d4800789498017bbd68aad8506c14ce171000961676c5c194266841bc9014c6b731a106c56396c560b0630d9472d9ad08b86c04422d896b8472632d9e53d513d6d4f49c69ae22215414adb4e5cc5537,0x7e1b8c4ac3d5b74c94d304d30908e13aca8c367b6d22cf0083b8160e2e0517081838140b3c7882e7a3323110e5531e8518837318adc41bd6d3880d842a11c162b72df3bf18e25e1a1b176e29c41b38e0b2f56dba913065ddb9437f19fb519e82f6e6319c89931920c6314988e1b56e6e05318273c144c060608e07e71c406c42,0x31e48a690c62560816321a544c7886c142aaba0b8a8836200e41792579502160e36051f11aa2b44fa205f590d926b8c42044c431161b26dc9ec92122c505c36ac00774c620d8b4120a361dd4d611c40a16220dc806493e88284c050c8c88ad42db1cdaa5a8ea182f18226c178e2b0b7951fce4369c6205e4524db93f5147c827,0x4a704416dd8c4c499]) (by decide+kernel)
def stopd8_13:=stops 40 [0x304e2feefc23e7f1a680447bf00978a51a5fca5a1f7fe04452812fefdc1ea7f0908ee510621e3fe502453d83357f7bf0880fd5fdefc025e4f8818d4348890b2029501203552e22040a292e28ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 1172 3278 [0xccffc67ce668cf0c677e06dab8d0e84ee2e6d5c6f39dda67262ff4814c33fe141f083d8d2cc1c8605270185a43814b924e0b48e77e90c62b106776660670e1062695e34ab0694e8f0d86946b6693e3d349b1a4b83493270d23c20d822d019c1b582571e20cedc220d9a4580304ac506f337f20523126f8470588428c170d866b,0xaf733cb33575a1b399a7d8b6a78699cb94ff336b782d0d3dc77e0a5e030f4814d8d3cc69de0f4467d603e678e19883f814ac4abaefedf34df0b10837182e20d3ac4791e20b6cc10d39ddf869c6469be34db1a6b8334d308699eb7c34cb77f1882d9a638162698634bf028b7fbf8f134531a17835803b8f45236697642e696e5c,0x5a39db47b6f86d08b88d00c099f98b65be84efc5c133d333579b3cb4ce6ccfef84de720570d018d4dc1a9985c3bf05370189a40a7c6a5e1341b217b829989efe77e1a95bd161b0352708352311e6a3e23c419e799ab0d46de9df86d2b67a6a2e0d44c9c350f083602cd42c086a0ef502d1a81800771a7f84266d634170ace76f,0xec09479ac184d5fc20b6804d5ec6a9635471a77834bf1abb8d5cc1a438d18c77e6ade356b1ab38d15c686e0cf4356306abe48e0eb8834032355b468cf5c84cd2bcd489e5a8ce7d6dde7a40b61a0709aab8d54c6a9e3bf14230841829ac060a760317126b815184d52c6a8e041351f1a898354347819a4986fe6a7e001dc6a763,0x8d71c6b860de6b7e4e1a07835bb05ff03cd6dc1b0d6cc26b5e35ab1ad3adf0416d9821acfbbf0d68d1e1809a7991a618638acf63044cf7c849e95e6a44f2d46746147bce284e1087029f80c6c488054e0d67c6a9635471acd8d65c6b26358f203f986b16b67a6a9635471a978d42c21080f1067b666acefc3587478841b05cd5,0xa43681af98d70c7a1bc0d7ac1b258d91c6c86363f09b1d8d8dde9b19845db186f17362f1b158d89c26c461d9b0f8d86c6c2e90da1bc35bf2725c6a361317fcd78c13f343360f1b05836076b1dc46c0635ff1afd8d7dc6be60de5ff3413230d35ef0e9af596b35e77a6bc62ffd1ed35df1aed8661aebb581ae991e86b9e035cb0,0xcc6d5e1981b5583d136630ecd8dc9d35fb235b31e88a3465a687fdd06d4e0f446d460da7c5ff0f9b4d8da5c1b49999b478da2c3b81b8d0e668a2dff7368706d06bfe6cbe364f1b1982f3617235f71ae38d78c6cfe46b5e3d455a8b356369b3da5b6870d9dc6ce6366f1b3591b338d98c8d97c2e7b21b4d96c6cae36532761b27,0x40dc6dee6e2e1227fa1046d9e36cb1b89a31021b87bd0d99c6c760dc2c0682e449a89b4dc1dee1b81836ff330d88de82e3bc61b7d8dbdc6de636ef06dd636ab06e34361f7a6dce36e302e8db7c1b6d8db5c6da604db3c6d9636ab028dc69ccd0db1d6fb336c30a77399a1b0dbd36031aff835cb5ff35eb1b5f8daec6d6e05cda,0xd9dc6c960439a6ec63d375f1bad8b7cdbfc3336f71b6d8da3c1bab8dd4c8d9cc6ca636470ef362709ba78dd2d2e6c0e35d723d374721ed965a6e86d70dcfc082204dced196f883336f31b6bbd368b1b9baff86cde364306e6604d6dc6b9e9b978441a1b95bdcdc9c33431e06da60366b1b1f8d06c222dbfe26e468c4086e3ef,0x8cb740b017716f93fc8f10931ad201771bc38de0c1bbf8377b1bbb846ee698cf44dacc6d36362f09b078d76c0b8879b9fbd1fe6ede376b06e7e37271b8b836af2369708f4dd9d183fc506d260d8ade86c16141e2e6e0613cdbec6dbe]) (by decide+kernel)
def stopd8_14:=stops 40 [0x44b1fdefc22fef7e012f27c40c6a1a44480901aa97110205150a240418815343c80815fc12280cf4cc717b69efc1ce7120a27f77edfef7e093388d021d0526891b388d0534e22e00c17f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 1435 3554 [0x28e0b08e1b05e40417e813edb5a9130641250dfc59cb37a15318ce447a09ac8e1b408d058dc0a6f6b265853b81c8c20487d168170da714b022b4ab2410b11b0b54f4251a88b6a04efcf42eda11c16208a31504d1983ffb4d8b889a626a4003c4a4c00bd288b61f6ed4d3d142f053985c48191064966084da40a6f268405dc1b1,0x2011d80f32817a9ba894d4dbda8bd1f4263e440b86e63108c9e814a98aab4c4d33d15d6a259d339487756da267b2992a848ce51c518842106d122788b4c7a341e050cc08558429c482136905839383896fa9fe13e88170d82146108498082c9a608662c4b50fe896fa9fe13e82f186c5931e213e02233349939340588aaafecb,0xf53194f1c46c3c47a342e1085d829ec0e56d7429fe26285914f58969b276702b27ff391e216e35a960101854da56a93d466beaeaa6e6d4d7f44e393fd3090d82e0b0ed042049fe0406095440884b51564ba9ec62a0d3d9011fe07b9644c9252651c367a34261437085990852294c9f6522442382d114f5796893b18e723c42bc,0x93dd6282389352c586c17040547885cac623d99727b24920256a0b86c4148113854d55800ee98c13d8158f0437d6a98ea6b42c46b8c10d82e6ea0285888f6403254a049fe0929c42d1ce47885f8003c8305425305c0f3626e512a44c419ff36d3431c400ee17941e10aa2a820d2ae6aac172490498c826099b45fd107fa11289,0x102a315c607f2b40f0456ab329932725a64c786c1747a132e33d4c9010d82e1efb4904f507808b5fdb4358c62571f18186c1710227d4447b2018acf79a801ff0470582e1b0d29aab1bd450b4e6b3954f6434a2263e307dd686c24174f5012655d3d0359a1c9207aa2c072f010d89f4105c364a4955631a80c9a8ee2cd951bb50,0x426536a52a836aacede6c67a9cff299770a9dfb22dfb502b702bafb50344431c03d69ff6f9e86e3245c598c2acbaa73d167daab992d8f0145bf3fe3d11a9aa86b007721aaba81fd711b5036a1688bc85be6e79fccd277721a1b0a1d8430d21c8e019332a902b26ad934665f3642fd954bda7aa87f5201651c10d82e28c164ff,0x7552da2dff436b9808eab6ae6ff2d277f122b84f4687d248b84ff017f22c54119aa22ff53bf08b69ec827d5ab1a808bc24fa1b18c9179fe8af513dc5844b7bf88f663d0c91f191a118aacd593e93fc170da1084acf6490105c36033188f528c172093ea05a9001dd224ceb6fb28d71db50b6a26ab0dae62e2fada4ef62453120,0x36278708510c219e8c01d72f5513c0946a68d281a046a26985bb67d30a092a9bac2ac9ac6241e23d11daacd593fc98f05c3617cd576513496d49ff29adab5a89ae24920ee342dd6ad2a1713c1833d1a2373ca64ff143f0865829fc4b0017f0954d9d75198ef211a8d349069afe8c9e820c970a4c792cfd46ff2003ba4d6cea73,0x253be721b3d909b95431c56090f43632c168654]) (by decide+kernel)
def stopd8_15:=stops 40 [0x3bf0fbf502242c80a5206782418981446c830819e793f844fcb2024288d8833a31123a20aa20a60d160122083e00cd5fc223df804bc869112164052a024288d90621ecc844d01517f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 853 3735 [0x9bfc312718d69472dc6534c145bfefbfc42c970a4abc5900777a98ccb558269ea9fa8837a334770bd2543c93c54e2052551bfe4b28506c37872128dff24947197680ca62eb5042d544fb26ff33535c8eca3d24134e6fa928d64c62dff18d43645248ceaaa925314a62936fe24eff30d45e31226df679334f4dfe1b032c868171,0xae2a279ae246a52a1ba9daa68fd4347549cba4aaaab7ff535b5a12caa08ef7b5d708e238a56b3bfc6ff32e7b2131a35d4d633bf103a2df717d43dc449b48f18563113ec649bfc113e84848344efd6d57563104fba617aefff4149523c59516ff13aec3fee80e292441f046aade7bfc1337fac715bcfb880e290d916896f93ef1,0x922908e2b2439a1294703d2388444020c8628c42198ce66541ac443c60f310be8483217a964a40c61a27021a690e4b49438228e0b8cafc139a710840c62166f729211c17798b18e0879cd483fc26307f883d38a7d38e08781a93d904c043ce6321b781a7b9434043ce724817c293d94e1aa84711ae89dfe0bdb448543553d5f1,0xc8d174bd13244b62ed3aaab18713643f181d0fb2441f0e63b8262215258ce6304f40f101c44fbb71082446703e32413376a5fb10adc775f494ddc254824a63233b3b68512f3554750f684693530f24bb95299cd3d72817a87298ee530de11c909112a55af4246741ea47724a242396e992ee334d315922903c44dbf60984a2dc,0x4922b6adaa0b8ef192482ff4d35156354c3b5a2e4a94217fd174bc52552d52f51294fd92d594155355d55f51cd533aca61]) (by decide+kernel)
def stopd8_16:=stops 40 [0x199068d0300f7406ac7f089f964048511b10924621a24416413dcfe4310fdc3ae3f844009fa242c80a54048511b20c43c0914681ae0914683d20914682f69057048a14bc0cec10b4048c7f0840cf00bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 1089 3898 [0xf8547f341b8cf74e239a90dc67b9cab63253b0d33d90405b24f3c8a258f468bc021be1214ff0f63d68d41710f44d2d523309f502e2315ca3d8d5283deb6c60f7e72a27a89822cacb2a839ac936e0565543dda7bb45cf531289e65b285ab6d0d4f66cbed03fd791a078245042e1516d1559abaeb8ef17d6da17f5147bb4900fd7,0x8cd16a8a90e5072bee4a4e335d08d347e1a08283e4d8fbb508e3920345e1145308758151c06460103c24e628c368d7047a1ee85c5078886307dd9a612291134210470da712f4244513c21ce03c111f3ce630d92c3539ee49224d0ce335285ea914e29172862fb9208334791aa31021b04206b0d1980438c4c7821bef70543018,0xb381d9a6cd851a91b956fc9cc81bc346e14570877a4393c0a960327072552753953d5f52d67d6a9a8f88d5759244fde44a77cb6a5e9954381619080423821b0485430dd7d162ea84eb03c408c714c6083e5e67a2e498c44f30e297aa2a8b4ee855509d68e72a4238ad06cc295a929c3f54e2624c3415ae283c4986c60a4d2694,0xa6025e6e54f5a079aa9ba9eb2a89e0bb3a66414431424eacc53e6c36d105d0c717387c63310f702a980cac8b46a17aa886887cb2afbaf39a053c67951de281535c0b1d2b98434d10f302a7933453b4365be4807c335f458feaae214c7a719881e052b467939cb662a08beacc33d090119c0f402228c90440b14c408f3b2f9435,0x7b36c98cb6e540ad9c124bef9477442b29842a5e4ea62a1c2bf68e20de6ea894062b2adbf89bf2dbb2298cf423895bb0de62a29040ad06f3154228c56056b2ec7cd0f2da98c4ad9803b85c1ff1eb43c919a52888d55cdb05c1fe20f4e0c84fa11c4ac5078ba6815881047b385102e487ca9137a05e43e494c940ba0f9499ec84,0x658999f9bd382c003c4b1a471b85418de005e52d9d98a4cfe8aecde21028da9960d219d92283c4419c659a61bc4a388420da705a9f4dc967903ff2863893b947001dc2d008390ce33942f5d942ee20437ac041d29df3968e1b925dc903b833bc7a34868c010716c48b2534f48d44f2952f548e20ad6598a9daa1033112aedc44,0xa44c6792]) (by decide+kernel)
def stopd8_17:=stops 40 [0xc055a7f088013f408502a6bb8d043bf183811f833c834782198fef7e1101fabf803c9fc16c07447a1fcd2025bee23fba05fdfdca2363fcf405dc78a1fdb001030066afe111efc021a42c80810283c17f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 1139 4037 [0x1da9e8ce555504929c10d654d71258d29a538c1421fe0a8f2ba9aeef18e4821de42a20bd7d8c94e484889969c941a527535547fd398518e33e294a9e8ee349e0a8b09abce4b310ee1223d2b500c2496982867152d0898ce0bc5f2856be866aee6eb24eb231800ee0cdd45103d8692cee21f6941ca60a87076a1cbcf649244c90,0x134a534d314a534ee206cb59c248be19904381a633b8549801174a60386364a96698a6dfe439149036a90da09a3b88011713c58660c9e8204f26142173bb882ad801c3260b88d892a59ca4c90cf90661a5bcd7742089700ad92046724fa234b69140020e0056c2167a3729c44b127784726325842a279da9eaba8ef67048d491,0xbda84126069bd1eb18e884080f4c9246437c66b08e28a848cfbcf5315697e6d70dd696ad6aade411e069ad9fbfa9b82afb3c4fda37ca79febcf927d4fdc9470de42a72a22814a73556411667c8cc96712724f53f6a49467e1bc5c14a575e792cf2e9ea6a4cfc10e03560ad2153d548822c8699ca2a02263792a509a77485c4d3,0x5e0ace01b301999335547ea8ea1edd5443fe1bc4a312b8b5ad50246704146069fc269a3d13252c294a99a9daa7ab0ab4a848b5269a345aa9b45976be2db41b9b35dd6654534ca87c4f3e124630cc827c4136069ec34eea55774c2a5c1782b18069c065e94d0256ceb12a104b81a734ea8898c90de1bd1e5197640f4d340b5aca,0x9d41b35d554544e27a70905790d478d71eb50aa30e82b595c0cdc31c43b848471334d55956151fd7d1465b4ee83246f267e8d458770a9f12f9c3c9518ee27558550d848bd194d3246449455bd5c55fd6054a56cbdac9789c8d595acdaa6c08db89ba4b4926df93722544627a309235866415620a70d4386a0c9834b69770a9b0,0x7132c1a9f4bb92ce0782481bc10283627523546f5de45251c363bc848105d847a353e1dcf70a7aa87f5055aa168d4095dba85faf2a841661a931f6b1a914a78988433880f47b254f31546ea2bab1afb08e5ca84a72413da86f4f4e4a3d7292098aa90dfec23962a27805f58ae53151bd5fd63d67542b1a3bdb56c1edbb1baa36,0x124bbb78988084f08041c891244c0349daccf0ca0a0a7a9e145910ca0ef0344b06aec0007a0a7a07c8ef215025535c90407e94259c67df9fc62148df10d5b8dc00bc1899d0b373dcff8a42b26f910079bc891bb4b40831c35661dc328c8a378448d36968418606abcee31c92526ce1f2cc378a710810d86820bf035561aa]) (by decide+kernel)
def stopd8_18:=stops 40 [0xa000cd5fdefc2203f57f7bf00bfde5bfe2fefde697f44b7965fdfbc1203551021446c8691188e0c165a342072184ff46ac0c47060b1d1a0bf8c470664468352844f427c90c092a3410518ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 1470 531 [0xdeb1426b24713b6c41b0425b6b4267242630b46bbeb7a1097dcc10d8884b605212bbd884a61093c849604b5ddad091c3a4dcf1090c908fc847642372119908bd199ea10681caf8d11c05e96821a8358ce52d9ae93506f8cd211590bd11ac73a0a198e93442208689b75d268173ede844e02adc5bb423823304e389d43a4d9cf,0x80ce42df0a3044da16da3167842bb5a16b842d302859e42cb216390b0c267faede81750afced0aec8cf47bac42b7210acc855e42ab2153810a8c853e0375195789eac33050a6c7a1bc11dc40474440c15768d510a5c2362ad0a4c851e428b0842870a71213b83681d35a1418484fe05084f6b6213ba3109cc84de27b33b32272,0x3c10630de863e4ebb8ce8636f474079dbfe86eda0c91dc22bd050c5c3a220e0aa712c50c4c861e430b1ac770de860e43030fb356b37d0bfc15863ecf2f442c721618b60e8a10b90bec85ee10bcc85de050bac85ce3f371470bccfd2b13abb1af185a1b7906986b2c6e157e8b52d5b9fad4633fb667d9e42cf21658fbdc85c676,0xd6780442c86de436b0358e02b2c15562255d2d1ade35456a1b390d8c86be0477121ad8d686ae1f66886a610ac7219d90cdc859e42cb1e8e7b509ec84be75bc6a10d90221a7bd8c962ad21616f0df9c3c434b23ee7204b901dc1b043470bd143430867e2de867643371e8bcf10ccc8432f08ea1959da193919e1f65b588646670,0x7be10f6c087ae43d308ee1bd0f3c8796102243c303bec3da1e3843343c303a08140a1df90eec0876ed667821d990ebc875643a721d190e7c21cd90e5ca319c661f6590b3c859637881439321c790e2c870e1cf68843b827b9e3bd31d5f8e58c6bce344f195982f4f21438321bf921bd85d0ddc286e636545627af048f6020d70,0xe442b2213811085181e2075d8221190883e37ab780a15f877168b7a439321c78431b7a233f467888f4773ecb6b441b220b8441308bba1958440f01bd5bc4774e1f6590e2c870e3d1667a108816011cc68251c487e61983a0acb7a20384403087fe121fd8f4fc8c21fb810fcc0c63b10c710fbce8473d43eb21f385186f10f8c8,0x1699dd0a8c8526427f21358a48c84c642332113bff843b9087c88a6444f22259111c8886433b344433b97a37a21f842bb221d90656e12f5303ecdd641b61ad37ff77110f221b8df0e570567a1d50ffc87b666873643970863e174fcdc5ebd110cc6f3ecb1f9bb5a429f148f908bc1c21cc8731a221796388440ebb48e08ee87d,0x946449f224d9125c8926448f22459121ce635120cee885e4427220f9103c85a6447f223d911dc7d163dd31def8ee7c758639671afb8d14c88e6446f22359119c545e27bf048fe22d710718837c35b61ad722319117c15a60aaf10aa8b36fff511a881643f721e590f1c86c6435f219f84307218190b4c5fea19f9116c6f44572,0xbe31d638d7eca30920c220eb0d7182b6d02a5934dd217ae8cd0a9c2ca49c847637087f3b731a7da6044d73ba2699133c8996774443460907386b7c15ae835440321ef850e8c873e5e8ea173a5a2da11bb9c21ec898e1130c897e6744bb333ed33ba2218444b72193844b303ecd112bc6f87938fb2c90b9c06f44ab7bac5129c8,0xce7d50107466855e562526637731a8a060778c444b081103bec2389398d28e227f913ec910ac08128c4ac0922c107781ae7015c67f5841a90f3c03ec1cc69bdd142ab2b0a4bd6f44f7463ba2659111c89e644ef0cc37a1db8538acd61243a30444c89d6415be050f8c869e10bac21bc40525674220c89ce44e3226f9136c11c3,0x1914fc8a764e088b82bbc15661ed42c5addb5436a1d3843437a217990b5c229b914cc21de3342b308506d7293b2133908fceb76d088b2111914bc8a5645270ce9c44930398d0de8a463dd71df79147c6b451b0212479bb6a28b845133a4d042bac0880e43e708f442ef08a1e450b080a4dce84439141ce6350c71107986bac15,0xc1bda2bf914bc8a56450709e89fe44f722719127c468103c43af7a1ec48af64577277422b9b588ade74fb6c21149cee0a2b59159c89be449b024563271157c21d5bdf607db6452f22959136c899e1125c889e0731a8846441322ad9155c84cc779d658e5ac6c0e345722a99153c8a964547195d8bd5c546627c3041ee1aef22a,0x8b6e45b322d7916ac8b4e099b0bb58517c22568c755a0224e457f225382bdc242fb08e6011263ed709168c3ba8cd608b3e48b36045973a22739134c9128c88a604091c71107d86bcc0888d82bccf2a843b321b383d430b217b924f42b72b0a4fc8486b7a088f23ed72297914ac8b26458f22c593c4587022]) (by decide+kernel)
def stopd8_19:=stops 40 [0x1efc025e4f8818d4344d86ae8d02a511202406aaff711fdd02fefee509b24a51c6c175471b056500cd5fc223df804bc869112164052a025fdb405dc35a0a00719fdfd82e4fe13d3dd07d]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 1267 4462 [0xe18b096ac6f003ec855f8b3bbcd979fbd2d3d1021bd601f624534f6544cde84022633869a2f845ec6000f0108186bec0822660aff1bc00bc86719bc2d5eeaaa1e26c9bc011308420da6e8893934d32534c20ff0d7b8518c089782bec6f28e1b951fce6a386e534d4a69a3782f29a64a6998ab4d16c63460bd6c546e3784cda53,0x182c2d12a4ca807b8e725d105e0986127a33ca711e848ea9ab5a860c85839f548d5017b1cf2e5304677507a338d01132633b2f94ad4b541f96bbcd1dd4608654764954d56150421070d7f851ac2276910e5b05819cd483577c0e5ea464044c494901140cc62115ecf38a33811371bc131489ba9b1cd254a04afd120bd119fa6f,0xe888a182c4d32b5ea7be6bbbe319d1ea910ef3f58cafc103d54e48d6b06a4bb2aa7bece5ea0089876a2a334d6b06b2ea00db913e8852ea27d2b56b1a0c81ba95fa5ac6084bac6af6b1ea00a1a633d0044c3b4951981951f98d48f7b503e227e0b0f47a93ea026e15c2f0910303b444871923a4ba08044c16a846b59aeabaa8d8,0xd206411e88ab040b152262911298658c5550dc239ce001e3d091f0a10cede6f8097a631988a38dc003ed9e025e8d021b3d14d2379047aade8370108e4b4f2b22b4aa00c1847783b32fca1ba9eb6ed5b561513de564569541fe3bd9c275472a76ae9ecb6ed5b5095f519adb1a68c60925382195219cd60d62d4d713d1b074a718,0xde4b1b0f0a398454c4a66f37842a07c8a2512a53f85253249412cea5bf06609214c7bca9c16824cc6ea27c6c2c6e908480f483d94c41be31d8bb539fa567a42a858ab7fa6ea1bf3889fb0de2f3d31f5386f56f8c1667c88169c5ea7123602a44c5209298858c6b505882658627c7031827b233113e784048f114f00b26911b14,0x71569afb7d31ab17b58422df0d8924b88b6c7a362e147b08ad8244228e05971b8b4d30f4674dfb302153d166e98cc239e53d1376fc64f645921ba6483323a68a19dbf925dc14bd7457d2f405af7b43588a5aea2d18c1e61d8d7d1b130a3b8455d21cbe8c6fd388421271dc154a0f92498c16fc919a64853263b58c41849b94d6,0x6e57d1b1b492025e06fe452338220da8dd4c621bf27d0df22c37409223b112abaa8867ee327d1bf421286697a9a077ee5319d3b53dacf0a9c64fa0b1ab7eedb56bf6d5ed5110de2910a65c3eaab3984936024ed2ab237e98cc11ca99f9e89bb7ea6269e8b0dd3134cf4925a89674ce521de476a38e292d7f5b30b41fa685f37b,0x9d94669ea26250b7d778dfca69bb62168ebd9af0cdf4925396c35af8ebe8d8fa531bf147f08af82c5c4b1904483382a2f145989cacbb67525c3ac9a895ffa8378ceeea6b473b681a55522948927dce8]) (by decide+kernel)
def stopd8_20:=stops 40 [0x1a2843b4499914c88d04ed125e84512281bd46827e4501469fc223df804bc869112025fd021404aaee2390efc22a1b1fdf782bcfe2b33794cc092cfeefddfdefdb027520ba7f69efc1e27fbdfb608ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 1071 4584 [0xe0b1b0ef059b010780d1c926e492f0cc5210c7b4dfa3289016124cc81de3b42fbe55690b11020f7a6ab6f0dc4492f03387b18933120fc0dfa40591f6c1bd1f8c7aaede27a437a555467b4814a9ce611a829061163092564927246bbd4923248f9246c922e4078246b8f5245d8488f33486b240391f1c09226f637e24879dc86f,0xc6bc5ee610d938521c22d610f48db7a3fd254c929e1236c917e48970906e4904611ea4a58121dc909622a2341c54e0b466a26e83d24bde8928e769286480f0925e10ec4893243984847240791f7c9c437e2f50927e76050de926e10924ec7a0ff429207c2194438da844cc9be9a338cb1c25ede2a4713e99de1e23d1b230222c,0xd926bc93563d1b3324d39268c24cf8499b24cb81499324c78f4349a6e350ce3311ea77371a6f409a3b831b722f7f17bd9210da4c58f46cbc0a478117f08bd849873a22ee4983092fe1497b33492ee49731bc420d1cc8f41b2b3ba4b7947fa92d649672470da4b18495f092b64957467a0b808bb920ec904e2287135cd681a358,0x7fc24fd927dc1a49f3092e6cfd259c92ae81549ef7a0ff47a927ac1e6f42348308be1c7a36760118708ff03d275c93ce493c649df249db1bc0d1fc63762f831e8d9b8524c23064205275c0a4e99273c9272cefa938e124dc283c18c676fd9c5ed11fbd19e9bc10841b4e0b004bc24e1926fc937649b7249b324c791a4d3781a3,0x83c9406128cc0824e586fd264d188128bce82108c98f44a2b73001dc25138df124ef8f5263c3351e1f1257cae9036744a2346219dd04a0b097a7001ddcd0d9f8526c231e4a1f1be1cc649eb3349db24e391a4d371a3ba4199286c5e24b581256c1fd4a172509925079d4fa50580f47ef092ee04a0709406411c42149708c5812,0x8d3001f6b780bb17ab2539b5894de33c124e19267c24bf93cf5242cce944610bbd29ac2234870253384a63047031252f9296c94ae8c74465c001e492564a5324df9266c24bd99bbd25bc092c635fd8c42ef4a1302252781292c0948e041049d71ea489926ecea71281c84a437a0947e044939e1da4cb84210251d9d4251bbd12,0xe0ddeaad41bd72c2388a92c1bc0a94c22c3609526d6018dbc00773b0d8895262de02eccdfdaf3d254784a8b2543814a830929fc71c518800bc6e18549e126ab0925385f5c118600fb2cf166007d837d253d9099a119f4b47a007d842000bc26e5807d8234d9e25ec02c8c31c13d05238834007d8234d9e929dc93e6196a305a0,0xd9bac4acb338958eafc06333f0dc14b762b682957e166e92b0c93ee42217a60d4abf08dbd208d415aed2aedad67e7e92adc255992abc24aab1cc4aa704705ab95b98b4cb3c4fae0441bc4954619889f6c21ce4788d182c9c0ece400f192a7c2362296152b95a142cf4378acf4a9b08c71254b8368259ac4208e24a9708e384fb,0x38ad4e20dee234a3895b64c1a810cdc4adf24fd85dbdd4adb0cc46de2e435c96bb4ad7256990959e33c8]) (by decide+kernel)
def stopd8_21:=stops 40 [0x2d2bffc4349fa242c80a5240090d26079a3f844fcb2020a2a111423cc0ad424e40eb4019abfbdf84407eafef7e012f27c40c6a1a444859014a80901aa881126a511c280b54684e6450a0e80d17f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 1279 360 [0x5a5a59391e7c813625bb4b234624224b1f273da3cfa5a493fe1657e2258f8108ab782ed2c6c962ed625899258784a9b9e96164b07096064aff257d92bdc95e604aef2575a325a15f8cfd01cc0a059ddb30de7a08ce8fb2c85c6779f9ea04b901dc95ce04fa6c782642c4420436125588b7c21b43059581dac095c6108cfa4dc3,0x14a308d392d9c6f873382cbc0ede4b4f259399a4aef257581967e6e2f4277379f658fcddafd4aa714b1929fc1c23dc90248e28c77195fa5b18f52cfc967612d7c11a1020f017691fbdace3892d0c0c624065bd2d6c96ae12d4ced2d3c8f46409f234b92d2d18968e8c4b434623d1812cfc967676966e2bf106f4b33092cbc259,0x7a67e8412cacea5798662d57ece8ce60de95ae12e4c225c794b69b87d96d61bf3f4e67e36960b3325a9a319a1738e7023ec9716afc4b872467306f4093060970611b2d2c4b7f33896f6afe311ea104711b5d2c59ba5bb92dcc0a19ebf41e97a20f9028d9fa03d91bd2dbc255d92dac8eb8c6c2e0c14b6eb2a5b13598842c368e,0x9fc62e8257e25edbd166e25ebb5897a6979f8979e1da71084257d99fb12f2de95f86f4bc725ad2967a978612efc31c4bbb025db81da5d98112ebded7e3b4a0323d399c40a77bc437892eac20acd6a5b4a97c4d6e24af0974e37c2cdc0ee64b570ed33a57b99a17592e8c6b4b9f12ebf6fd1e9c955629672541823fc97364b970,0xad92d1c97fe2bf4b03095be66217992b0dea559a335ca5bc1a545a5a2ed0907253b92fec97ee04674bcf25df84bf33b25a5af907ace1bc14b1b1acf7819e1786fe97de35a5f5852da153189aec496645da421e1b5325f384be3254d0df0b3b03bb92d6c968e4b3312d3381bebf4aff242ef7a955e296b25438240c97be14a071,0x967a97f64bf725ef92ecd191a101e212c1ccfd8226199d892cdc57e1bd19ec085da617938b33411ccc8258fb1467b25fd92fdc972e12dcc98564c2708bd041308c983e4c1b2211907cc8156408b1d738d89c24c1726099303c65a6310f153389afc04226436ae1b4f26059301c980604529c23560b3f058f8077b128bb477825,0x6de04f5317c1be3106c046dc0879cd262d92386d07a62b926298846c7a36d6011b723de36be0b470a319a17d810243c8ceeafc4c4f3b0c1312c7a97364b770bd1020fb840af7b4e0654d626c300dad852ac235e0b4303bf9666a5859093d217b87d4ab708297324a8f081216119dc97f64bf726239310c987e4c3b203fd8986e,0xcc1326c23d4c970060992625a647a32582263dbd4c630ee262f9322c990e4c83178c608698b6442461b77211c3263f907359314c1c4c370782263d8de251c0c1112c6dcc088df95e683fd30dc1e263b8669317decde21028da4c734b06dadec1fe249c6698def43cde8420da712f4131ac2023764c67263184de91c4ac211f03,0x99de4ceb099ce4ce324cdf266d9d4cd7099a6670f4ccf26659331d185e941647b722139031c281661330c265f932ec829df24caf18e38be5c0b5953789b1c13160e993e212f0dc5852cc239e4cb7073782d2c0f06426599de6995e48e1b4cab0994e4ca33a993e3d1b83008e38962991e4c371ea63384f48e211b7b262bb9c40,0xdc17a25a9926af9d4d5b26ab9354c88064d4f26a59351c9a864cc702969f6616ca9cc4d96098f73a651884cc371e0b4f03c3934fc934ec0ce9a6e1df43c4d3309a5e49a564cc709a4e4d2309a3e8cd69a360f2b0cd389a2e19c0f126899332c99de19ba2cdcbd343c25a7bd4d0b09a0e4d03267f90ffc299f64cf726799331c,0x11c43304108e3b40cf080f75360d189a96133dc8f7e04774d7f01e25ab926bd9d0414d47099e64d7726b984484a0f08f7612215840cb3340b70a0de25188c72c5f36168a9dc4d9e413264ca7109b86e4c6e1e016a6078b026b79350ce821ba6b5a30501e209a56126b39358c2c]) (by decide+kernel)
def stopd8_22:=stops 40 [0x1432041e546814e81112040cb4692102649fc227c4fcb20206aa1454418c418425040d1c7f088013f44859014a80ae22000b305213fbefa87f14b9bcd2a04e21c402f946a32fe110017e820be81697f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 1379 483 [0xa6c99354c299fe4da3096be4a1323e191eac837883c4e8814f1814cb31cc1834930c6097d18a9ec4da6009971ae9956213f037360f4e08e982d6d20e88238ec0fc8c80f04d9f26cd9389b2e1364c24d4f267d90ce3349b1e42f5266d9d4e243ef240bb033426c583d38639e2f9f0b4851b1084ec372e371361cec11c73a16ae9,0x85c8f9e47b323d784250b909bbe0f19d07ec81b674e62c730e0d26c692e426ed9375c32e29ba646c117d38a9fc4dae21430dcf84dcf26e59371c9b86174dbf03706074475c16be97788f4428c47d323e5901e09b7604db73a7a9b664daf09e9b2e4d6f26ab9344c9a0647c7206b83781e9b56492d6c7a91cac29b4e050880e19,0x270785382c28de073260d29c10a781baf3ba703947f34e032470da6ff937ec9bee4df326f78852c7a3756011e70209a1e125b1850a3d349f0c739c74476c21e2837a4deb0cc103c3609bce17a20847d727c48d2e03c42744db326d7851cac0a778a0f48e5619d360c9af64d5f26ad84d0b268384de30cd336d18ef4b3f259d92,0x83671c4939dde8ddd8452fc23e6139cc273784cf3539ac9cce4e63272f9037c1ccd8d2bc9cb64e5710ab86edc9ca61393c16ce3789c9649c8e408cf35390c9c7e4e3b271b938cc9c5e433829c561389dea4e23270f840df03310e65c69560c75c8becc5f5e8d06d386c42a61bb302976047bc23d61385ce823ce4e1305b18de,0xcc16de4d2b09d26f538cc9c5e4ee29c464eaf275593a9c27018137bc1cbcf51a5d1a3f2320f4ccb09a5647ef46275193a7c25ff9274d907a5ffa319ebf4e9709d2613a3c9d1619a4e23274391f9c8fce40e30a710841b8c4195419042b606f0c377e13a0d2c6eac9cfe14c3023ee0b6b1bc49370a0f4218c676fd9a73dbd37a1,0xc12a8b08ff82dec178ce9dce13b8c196f89dbeefe274bbd4e430cd4787c4dfb2b8849db674638cc6f2c16ee03c4178ce9dae13b4ddfd332c9c7e4e3b0ee1a6fb84f413b3d2c1040f38e23bfa76582dcc09d8e10ce271b819869be6e7969d864ebf081108fe61039ccd3aec9d6e5196f86550e0857c378e14c708fd93acddfc39,0xe9e3649e2e07f82789a307f883d3893c3de9c7043ce629e168c369e0e3d4f0327107a77f9277d8858c9dee3d4ef302775a5a7619201c81de03d3a8c9d3e3d4e73272584e0f27a49b99d0293afc240184eef08cc507a7106551e7792c1bcf07c6330480c16fe1e26a5ff8f40f4e6f272384e0b0a7038137fc6bbbd3bac247f70c,0x738638c9ee602e0c9ede2f4f6b27b393d8c9ebe0e9eb644daefa7ab93d3c93ccc51c0f04f5314713d3c9e562590b586f5c278d84ccb22da77f8413d2c93cac27a393d0c279fa335a79d80f2f2044f3709e664f2b029e5e4f2b05e885e40845f6e05ac859c37a60481c9e4e41cee13c5de82791849e3e4d2b09e1604efb078c41,0x93f7c88c640f727ed93f5c9fa64fcf18f18bf7c9f9614fc712658703c37b612270905837cc9eae0b9778a849864fc3332be27a9f7e02e2c9f762f4fb707449aefa7ab93ecc9f5e4f9727d593e9c9f464f9f27cda3e1cf64f97222f903cc9f264f8f27c593e1c63be2fdb27c184f7f06f993d5c2125b93deccc3ddc1ee64f770c,0xaa09e504b28239410ca07e503b281b940cc9fc61279393acc996e4c7f25b39287c902646af221b83f2f1efb8ee8c734634b315f2fbb155183936d8933c30460daf05cdbbd50a05e502b33a81399a8118afbbe3ea80f9406c171e501728099403c2a0161401c1cda801837ccefa7ff93fec9fbe4ff727f993fbc9fd64fe70a7f1,0xe7072fbf16ffbb3ad362833ada84d917a235903fca12e509307bf634b717f58bf0ca0fe507b155383a8479422c21421cad420d1e2233903ec1ac339a71b3d9236a0c6e6a0fe507b07bc65077332e871741941cc678633bf283782a9328358bd419ca0c6218f0e098533c24564fc709efeed5445aa0be505b282b9df50530744d,0x86f02b22eb7391e241e35a0c611a3310ee05c6e4e28699433c2362a19650c70850c32b50bf47888de410306b0cf7fc78863aeb1a5d8cb6c5fde2fc7250bb285b839b5063732aab14358864c382e14d3091793f2c9f06611a7bde50b333428cb5cee97bcc2a9b28578bcb73ca0c650ab07449aa14e50a3284f8667a28b69dc12f,0x84410b342d511b288b866a2263eff1f7d9196c8cae3ecb1f9b946086a21e510b2883810865c383614d7091993f3c29f0e0b9f2881850ff3be072f50fb287b8145bfeecfb6da2399041ca1e650ef390d39ab285d942dc3350eb192d8c95c74de3a6b06cb73c17a87383a50e30a1be50db02a1ae0506746062cf11c75de32df1b2,0xa246511f0233ba]) (by decide+kernel)
def stopd8_23:=stops 40 [0xfddbfdfdd51646830686992c8d026cb2feefc74e7f0b383df843fc14a013f0e981e98123803357f7bf0880fd5fdefc027c434bf8294ef04141470102fd1a08790207ba37fbf7964c840828e8d5a04ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 1780 5090 [0xb2d9a34fcfc9589d798d9fc2116f86c5dbc85cc0def80b8f02a2ae3705c367eb515328a79452c55b44428999451cec51437aefcfb599f99944fded44ecec513728999ad4b46a10d8d9aa25e3f37588db51b62b79f69f9db2b6a8979288d9445c5e5536144ac63ce2ff328779424dac866c383e0b8b0751270a6d848dc9fa6cf9,0xaa3464a1a94b5467c5ea2b6512f28cd8aa4ca32e0e1706519328c78433ba166d421b6236d46a8c59461c5f1800ee0c867c384614df091d93f5c6fca8c18545fca2f64bdb31b6b353b8f92d515b0a2ee05173072f516f28b58516728b1946338cfd8a2ff477e31a7b515f289b8515b23d199f7386950b368268d8c8d5a5f95b4f,0xd947dca3e6f47d51ef28f5851e728f199da8d77cadaa26e9631cb608df3877121327f1b9c39eca3be1476ca3ae198a3a62f51cf28e5851c7028e183faa37e51bb28d5946dc28d9bda8d7b2b6a8d5b306f3edcffa06a8c59461c65ad512f0263d62ff728799425dac868c384e14e3091f93f6d9f2174607a7156d51a70dfadbf9,0x19490ca47e523b0cea46e2cdb633451af289d9d523305ea45e522b05ff650bf7ba8419489ca446521f0249ae21a70e158124327f3abe5486c290b9df03c67a99966d1465b1dc300f7078a42611dd1bd780df21a1b07d003dc229079482ca40e52033b89ba968d51ab28998a396c324d3045de437d64fdf485d389687751ff28f,0x853ac24964fef0ca93d9497ca53e529b294b84af6a9498bd4a3c7bc6528b0724b7087714a1c29418527f28f18527b292f948dc09dd49dca4e63d526f29359499ca40e5263214a4be524b292399a8f19481ca4b62c1a5f6337a06820f7bc9495c63de2fff025649860ea4a621ab0e178539c248e4feb4a9279480ca4965247290,0x1474625ea96982d8649be4cd4b3de8df193fdd21756258a9659483ca54e52a32907ac668a366513f3a18039430deea10e21b30e1b8124f27f9abe53bfa0a93d82f52c70a586052bf0714aec278a3ce148dc0a56e52b3295793d482ca55652a7252a321497c9479ca4163b52d1b6337a06c618f98c00d18ac936c45e621af0e19,0x12935947bc56b6d86a0422fcf025649ce21bb0e1f8121b281b907418148dc7a0a91baeb685e05dc60381fc652fb28f59490ca47e14bddea93f9499ca3d61291b94a0ca4de2b9b6cb54bcc17a97794bac660d515f20bf2ca5ce4286b916e98938c436e1c3b0242e52e307140cc1cfe14aaca4c614b7ca5b64ccaf68a5ae4a36e5,0xfdc37de5337299994cbd1829de424ae121f281f93fec1d1690baf03d58171cffc0d5ca65653270299181523b094aeca55e52872939867148dc0ee7aeea55b4754c7c17a98d94c5d6334cbdaa2c6673e031e318ebec6d165313298794c2c074601650db5be5bae24eb3ff21770df994c1c29819df03824a6503b074394bfca3de,0x3460f30ea6def46fec29e6125b282183a3ca6d6532b2993814d9ca6c652bb295794d7ca6b610f6ac6d51e363d6a9ab94d4ca69e534b58cdb61bd1351fa1b2f6a8dd9463ca2ce514f3bd447c75fe3af71b4784d2fca68e5343299f94cec65c631f7098078bf4ca1ee50df2863b5d428c5bb6508b15db8aabc50fe26eb042f6f46,0x4a65614c9ca5fe4f52fb1e8a52cb295999c549dc1ea49e67e9fabba956d321b6237a0682673eab1f038f19c775e31fb180982df5649de013f117b885fc380614f7092f9411ddfc3a4de8a53e529b29c5929c3948dccd09dc3d48dc9186a9c18bd4dfc67fe537b07198729b594c8c11c526f08166a6eef4bec56f42d0f620a537,0xd51bf28c9945aca2a66751231d8184d30c65ce31ff0980b8bf5ca1f650e32865adf50a716ef9423c57762ab3144189bbc10c1bd1c070dff814fb024c61223282593ffc1d2e90bb303d78172c206b653cb299594c9ca78e53c329df852b307a92793d4eeca76e14acca76653af29d594e9ca746539f29cd94e5ca726013f29c78,0x578619c65be7a3b8233a9fb8d8856331dcd62182e994fcc2362a7de53eb0a9f3929679ddd546611db514715b9b89e8805ec220aecfceccf405ecee0176e53e3026ea3043629c48176c36b3cb9aa2de673b0728cb7f9a1c0b024ce504f77f0e9b29e58f54f7ca7b60bd4f5c29e9814f3c1d3887b5478db11b6c37a06a3f4765e,0x5b54230aa0f90ce203c239e92ca869ec59ce76cb7d2b24f7739dfc53eb0a8365417331d865b541308cc58540f467aa80e43bd0229fd810d6b8a7ce042efc4b11502c9501ccd4b5c227a9dc15862d155b89bddaede7a3886370bbb03db8175d9e2281671662a5fa6f1dc51821b4a8064252c2eddac53ff253fb3352d32561bb82,0xca304367a247d09358940c998801ee0e7b05e7896a8a6544f2a259511ca3e651c32a21950fca8765437467a0290d6a10834cf23d0712cee83c487fbc707f8921cd51cb523b0b09a6584af1c5576288b137d83cf41c473b85e381eec0bb6020701af83d540b219d16f8a7fe04577f14fbc20bc300a54332a178669ea856542706,0x22ff11e24de358860bce54a708d891f1882db339d528ca93e1526cad47dca38e5497062a49b587a026ff78e5be71523dee5be07001dca9160c367a2a90e54830a8fe547b2a3b951cca8de147cca3863d5715299a64350c691c36c16c7cfd2cb1cb747a1d8e05e3088546b33a66a8ce47a803dc277d518c05e99517ca8b649515,0xd54ef2a75854e724e2b62192838230308e3d8cfc49cca9c6258aa6f9536ca9ae54d328ff9473c1bd530ca926548b2a1d8016b7a221993ed3336876a52b4b01b9f838ee0bcf005ebb9d533ca9961531ded47eca39605530c018a86ecff52a5f854bb2a5b856a96654af028fb9471d1818b04cbac0c65be7a5b86198cea956362b,0xde4603655272a919547caa36250b11838f4714c67e24ee55172a89817bc02d603632550f0aa1655071ed540ca9fe762a3f651cb0a059f5b30de7a08ce8fb2c087dee0e55bd4a46a319be43418d9ab23699fa3f4f2f55862c422df0d95e78aafc511e27036bb79e8e278dc0bd302a7d802f6c00b581f0c0bd6cfd62a7b854f30b,0xaaae55530aa9e554b2aa39550caa7e147fca39e553b2a9b954ccaa5ef21a46cd552b099b4facc7c263c771dd98ec3c8d35c65]) (by decide+kernel)
def stopd8_24:=stops 40 [0x2534252c7f34113f68073e3e1fc29e1fbce02c501071fdefc2203f57f00893f83380a59fdfd82c4fe3c93d836c7f7bf08bfbdf804f88697f44596f69eff81648329fddfb7fbdf822cb2023fb4fee0a12cff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 1558 5391 [0x30233b81eed0d96e7896bc1cbddf4ab2e1564cab1e05562c084e34de8469b61180f8f4715c0089849fc2ac3855830bd557f2abd8557724e2b62192878230b08e4180113093d955cc4b4aade556b0aace09c6a04b9530ca92e0917a209f35c669f134044c0aac63e56b30c1c7f05ef81557dcf2d556ce8217a54c30203b83093d,0x55c30bd55bf2add8f91a938ad886ab6e156cde8e4584f128305f189621eab36271a2ab3854d72a639526c122f44261aab5e55ab27aad38662ab46711a9fb5c66cb18e5b25032acf8944dce461e0721cab36664e350a1534ded07e127adab22a1ea8820dacfcaa21719a6e8df51f699dd1f658fcdc80ce2e9a5e76fe199e869be,0x4082da0d578c908e4986625160be712d120d559b13ad556f2aad9537ca99e54a32a47a401bf7a21e838ed25aaef90c72d928b81576dce0e478559b08670662ab59d54db2a658549f7b935fe87a47345caa1bd575de8ff407aae784aba64138d2316a3e36a11a7184604e3d1c5b09e250e4082ab9e0cb513d2ae58f4275a2ae38,0xb64a3e086fc392e01f70abd64ab9655a7134d1039eaab5e1562cab06434f2aa19540ca9e654b3171f951cc1e66f45c46c65b0c946c330bef12f9e3154fca9fe54af2a378bb577f41fe8413ad4464d5aeb7e3687ea641d8984d39c65e6460562bd315618a25c4e0e0f11e8e2f84251e0beb03e3817cc037e0367273d1579c7c8d,0x3a33d1380d1d562312d587cac364088762e1561709584cad92938411c632b078560b007b8e7055cf071410ab1e1552caa0e152dc0a8f63d5607132d709a4a4621c30e4d8156accc996b38ab0e55470a9ee0fcb7d5aa3bbbf879b809b6a20180cb71883f9c04db502ac06269aabfe55fb2f470dbf13557dc4b55f32af79181781,0x597dceacb623556577a2b1390ac0e4f56030cc5416b7ed9616c94adce4626071ac1e132a99d0aaa6f683fb7c548377ff455af0936d901aaca60cb6ac9e1198f0ac4e8c4b5c682b25856472b21be168a3b1b7a2b1f92b1d82d88608e33958dcac66562f4633129305f9896305562b22a8ab2677aaa79542ca9760547f1afe8ab1,0x2e569708d88ad264ad1e4462dc29a9dd02ead1656872b41959fc92bad068b68eb6d47c36199cd7834eb3b87cdc9c2c4a661873005ff804dc20aece2cc04dc277d59ecee017f656770ce6e95c3e6d59cc0bd3e06a56c430471bc27894b82fdc4be77551565cceaaae550f2a5f8b7d521c77f56277aacde4f566b2b339598c196d,0xb5d7756764636a30b108b7c37aede4396439467702fec256c7060381f4c0bfecfd6ad8656bf2b5d95adc0ae35bc6918368a6e12dd69a92b598b98c6d3e4295abcad56125370cc871c0e4f9dc300c0f9e56a7010b8d8ad464ad3e14ac348f21c763e369f0ee057b6289b0cc672dc71e8ee08cead36362158cf9ddcd68305fb004,0xf2b2df15a1ddfcf55b7cadb6663b740fc7ab6b95c664c0900789e9c42ec5df75acc3e31fcd5c56d30253e3b50f50fb15aec318ad0604f1222f6a5ef343b2709a778c0dc2558e28a309e8394e425360c0b0e830195c0dac8aa3bd5b2cad6e569f0ad1e159fc6b94715b3c95b2c3ba8c67199f6590bd47d9e10adb5bb6cbed05ac,0x71f00a19081826571b2b8ba355e8dab89a322e69ac37db687656469e6303f22bdf15658a29c4e263d072ac254e0303c0fae06072036f3aa82b6795b0cad4615a4c2ad16102ae1e15c2cae0e57032b7f95becadee56f32b7795bac033e56e702b7193c239eab4d6e5bee34f87c79260c0ec4a76019f025460f8c427ccaa67056b,0xe2d54413f23087888a9a510d2f56ad59a843b70cc3f572710841b1657ce2acf145589c6c8876c39760304c0ae7e370305c00ef81f7cae760f13996ea9c42c113707197b8439c66255640c2603c4ae6e3d2edb02b9995cbc2362ae560f55eb172b15b6f669ed3439bb1a7b846086000f08875c1f26060f082ae4e15c8de8396e5,0xad7aa0f15e0de8ce7b2d672c3edff4376c4303c457a0abbf8112b7060d896271c577b07aafb8b1539c31a8180c12c43c61cc3084acc8de2bbb857732bb795dacaece55f359aabb186c9a1d998e6fc6e1634ff2baf95d6caeae5753197d9182383c0877c397e574f2ba584255e061700ef80dccae8e0f05458d42f52ba19d4abd,0x2e56e328c4f55ff2afd8211a42b5b86914b6876de8dd55beb37d86a09b83f5b0766e39c71b878d41c65fe3203060ae304f15f58ab4c5166271f129f9043ce1cc70225760c1f03f18186c035e037703fd5b8c1f9eaaf76157b72bd9a2c6abd795eacaf4e15e8c2bcf95e6c95e5c6d5e4caf1e578b00d7872dcaf0e07f892719f4,0x15f4c228e1b1dd5f3d188f4734c3bab01956aab718f511436f169eab7d76a09d90aef6057772ba391ce58d42c19039060b630532b9d84821eb0e6584095f95cac240af9642be383e3f6abe195efc33]) (by decide+kernel)
def stopd8_25:=stops 40 [0x3db984fdeee227ef77213f7bd109f83ed3d79f0880fd009f84108ff483f7307f7f710ff20f6ff440ff78227f8019dc08540ef409047f08803e27e203106d0937106b106908ff01271fc210634027e94f7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 1426 4845 [0x21603c251c4bc77471081011d0e73845078a42643b89602c1b058070bd115f7cafb614d7c9600c21ea6be112f0c63340aaffe57fb2bfb8473ae351702bf991b57ef043fe21fb0e718737cafd657e7039a657e33b9eabef95f6c9484c213fd535f02beb90ef4bbf18ed4215f4c73a60d44c96b8af9e21f7039b615f5d188f6477,0x442e1dc06dc1eb0961611de839fe58433b88308c6eb07e8d57a36b0761581ccd4bfc082b04e58231e81e3b825e78c368b06e5833073be0d47c110581cf32c17960ac00078f54aecf63477817738d703facb04e582301f189afe4bcb188d8c581f073b61351b2c0d8360ba70950c110381cef2c0b938ee078082c0985ea0141b4,0xbc0fde062700dd80dec0ff4e21dd078b0e6f4671dc0f56ffa1b1dc310fefeb0def4741c3b86158962b0d61dc3d25eb90bdd6b0ce7440f0bd50c26a4291c42106d156b89c9c44360740cee0611b58b0c674309c0fd6585f0a03148dc6c3b95f980f05616c7a082c2b850842ee03119614c2362b09e15186e073ce0d48c2001e4,0x58b32c57a355e8dac55812f7c5fb46b1a1cf78352f18318222703a2614a7763d0586b2c2f81613c249e2c5383d4eec207fa9dd8125edaed4c16a58d6b5a92f5cb146589f2c4d9625cceb12613b3f1cf58dc7c6a56305f3b8b11e1622d6fac438dac418afdc55b628bb139583c12223110f81d0f0e859dd61fcb0f61cff2c3b83,0x5d63acb05e1583c298384be75ca978d4adad434c59a1da18e7dc6e5635371983918358affc55be28bf139783c08eec3e86f7d639cb1c61637cb1b658d72c699633cb19658c72c61962fcb176582b2560b0a6064be317ad1a96873e635330260ce000f0780fa18643c212cb061b81fdc0c5e037f2057be962dc3312c72b81866,0xc3a3637030fc00a581ffcb2261585c298984bef5ba974d4a9ad33562ad4044561d170225a60c3b083fdbb3687f16d372f0b21e1590b2c838590300d58dac7f83c4e629879388588f66d0f3b471b978cc2c096018a30c2738cc4b3c001e06330035641e80cfec258fb020b1ee58f308d8a58ef07c6256130a6164beb176d1a76a,0x5b646f13bbcb28eb5559431ead4ddf2c1b8593f2c9d9587c298d859372c99964bcb2563b4b1cfd8dccc6a76330f230770782c939648c44661d1f084b5c0c6e014b01c1877ac8f83c59cf45486bab0664354d0591b0ab0d9298b93bbc3bc3d27a96aa1ead1296a695a333136a108369c16580e2ae3146389cdc80c3302c8b888b,0x5eab2de1deb2d64e1a019659d19ae3336596346219acaf81595b7a3bd07b48d6697a0acab907847031d759537a1e9c12df460879e8a646052b702ca7948ec26d192fcc5cb43b4f1d018dcdc6a8612ae71467912a39111d8749c18861d063b2b81c383cf41aa6c620d809638594b07ab118531f1cff8d4fc060f622370e91842,0x16597f081fe92b17929978f7d300d62a5b35286a67dab1269d078354f07c6230871579b5c9cec9a26a146230830a3044b9c20ff0f597b02b138662a65653272ca784f497f64bf705c344594b02ca39647c2346d10e81c21aa58d51cb22658ff2c778420ccc1fc111fbd43a5e1d2b2c75962ec0ff107c60971859772cb9854aec,0x42e37431aab83ccc5c18478b03c55f628d313a19672c448e59c77beb386166fcb37659b72cd9966bcb35659a72cd19667cb176158cc29999666c980eaf52d5a93b533cd588b4e84c1aa983e3118458abdc89cfc448e1d3346089798314c100e064301c7bdf199b2ccbb5d664c3312ef2b8189e598f2cc5877acc39660d5fae07,0x7782b3fe35c0e2c274364b3f659d32c7792cfb84b3e659ef2b1d9299f859eb259e72609aad4b36a4ad4cdb561ed224b03a6e0f8c425ee0c576b8405bd355b01e0acf181677cb3b645b533b3359d76b8ef1303d6d0b38d113a1b1aaf859d328c1309f157f89d2c07ebac75856370a66e59cf2605ab54b46a4cd19d698834ed5c7,0xa964d491a9996ac39a449e074eca31097f8317c8203cb45e3a1f1ba3968acb3a60f5a2725a232d0f9686cb42e5a132d07806acb41658ff2429a1842cd3598676b63a1f1ba38d58dcd674c1fae0663619861460b04c1581828d77b93a7b9c3e319897d8316c060323801ab01c98ed4c7a068061d75a07028c26c9055de4b406f7,0x18559694cb49e225703a860f8c4260e064b00a580e6c05eab496f4b16a46d11591f21a0682b48e56432534b2d2184c1f260da9d4b06962d489a2d1f87787b30d7470c6815778d75a3b1d1183567082614e2c1715838a36c4ea60313cb46e168cc244a6074fc1f18226060c67063180813002969703972c898563f0a68e4c1754,0x29d569dc583569ccb47e59470b4de5a6b2b238534f2d339698cb4be5a5b2d2b8ed7c744e374b1ab59198f9]) (by decide+kernel)
def stopd8_26:=stops 39 [0xb2815d822181ad9fc002c4838a05cd017e8535405aa05dd069e82c34298a0c3d053e80e54042a0334227e0fd0d2c40b98440bb816180728fe10bf07ec1bd1c07e847507860d2e079e7f0810902125fbdb80a4bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 927 5790 [0x90a4ed9c745e37531ab9915878a39c3ae4912f81d4f08637874194cae0746af511768ea34ed8c7456374f1ab791991918578896c0ea5863044c3c0c9e1039f4a47d919a87ca62992039677b3a0539cd39a6a47d82751455b0cdde21f2ecc32b0b146f9de12c1d4707c63304c2c18d60072c0007ba369e81e992ce4d790072cef,0x40c099184c7c9898b934011d1ed7aa763a0d3d418b0837822afac5547fae8b52386ecd43e5a3a4d3d102e0262e4e9b519ec83edb23d357b02616607fa0f94fb3574da744d490304ea72a76d63a331bab8d5dc8ac4c51d6444c60754ce6b1aa831cc3a0cae5703a71ebfcd45370ef0309b1ae25de3d755a27ba8d943bfa26a47f,0x93b552e540c66a04d759a9e263343fd1328e2041108f40f8c755a412d8cb75319a244d76eb3524dc23d457307d2db9551fcdd76a70cdbc51c3776a63b5016a46d6c9aec34654c0ff4e099784f82fa07a7847100c2cd17a21052fd44286da08a7786da756d422b59159c831e48abe94c135830641e130bf185d8243727a3aae05,0x34757c0ff03c4f134777aca2cd4e5ae435ec691378666d247f623f7264a7a6222bf8538188113372913c130912c2a36d67d1fe812891a7a17aacf5420435aacb61d6c3cd4f2406aa0d141e6b37d565a5e0dd69bdc35243c22bd915dc832e422b9a4df29a6746e35870642e4619630c70486e4952c462e22670ead804ccc98997,0xb2278ef47daa3b5d66bead491b20d192d6d3b9b7746c89e8f35466baad7d1a1e7a8b0e13fd06906d9479b2df46a48b9067c3bf356e6cd4c94f94c1fe8cb79bded3593186d8f40f13cc34df6a8d36dbe0d3a431ae79e63cef264a7a30db6f734f4d62c27ca66b1e30d71ae8b379bd8d3a3f1a018f6ec7b6e913d166a72d721af6,0xfefa64d569a408d815a9eb67d565a83e7e26a4918459322c79069c22c3a534d33a4b1acd8321f061ce30e32661a6922770eb3804d2c989a3a4225a44348a6a713d8b052d52f5428c3bda78353d33d7d9afab4f51a923e241162c1d238d65c4986f822730eb18908d34aa7a8ed2356c66d13cd869b2d69547db2df56fa4df51a7,0xb540a821a1e6f429166c128051e823303d382d2146d158b89d6c811d6b1b818eed64cb0c7b040d9a543c4f481da9c42c140831827b20848a1008226ae0197d22362caa28815a7ccd422cf998c70003c227a030610f1efe00c18646626a657031dc9c6810d883fd0901b5233bbd41e7dae66ef3d0d67c1f18ccc3ac4b66d77781,0x6958c43ba0fa9a2ea2d19166c33876def4d68c61e62df0d8958d8a3cce9ea1d6f09ad84221353063f874198cae07566]) (by decide+kernel)
def stop_d_8:=((((stopd8_0++(stopd8_1++stopd8_2))++(stopd8_3++(stopd8_4++stopd8_5)))++((stopd8_6++(stopd8_7++stopd8_8))++((stopd8_9++stopd8_10)++(stopd8_11++stopd8_12))))++(((stopd8_13++(stopd8_14++stopd8_15))++((stopd8_16++stopd8_17)++(stopd8_18++stopd8_19)))++((stopd8_20++(stopd8_21++stopd8_22))++((stopd8_23++stopd8_24)++(stopd8_25++stopd8_26)))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA stopl8_0 (LA stopl8_1 stopl8_2)) (LA stopl8_3 (LA stopl8_4 stopl8_5))) (LA (LA stopl8_6 (LA stopl8_7 stopl8_8)) (LA (LA stopl8_9 stopl8_10) (LA stopl8_11 stopl8_12)))) (LA (LA (LA stopl8_13 (LA stopl8_14 stopl8_15)) (LA (LA stopl8_16 stopl8_17) (LA stopl8_18 stopl8_19))) (LA (LA stopl8_20 (LA stopl8_21 stopl8_22)) (LA (LA stopl8_23 stopl8_24) (LA stopl8_25 stopl8_26)))))
def stop_x_8:=toC256 stop_d_8
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 147 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nx:=stop_x_8) hs stop_cfg stop_l_8 rfl h
def stopd9_0:=stops 40 [0xa500803545c08005141400950d840030054c1e00810249009100cf019d1981c1282e008f00ad03d704803643c009f1a03800e90280615810038760e8787f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1695 150 [0x9e6d10f94c37a60b87735de534d34d34d34d34c94d3126a477345a4a6987ca69a6992b2b299be5317dd597794d34d34d34d34d34d352486f6f5281a0981f29a6992ee26482f1aa1be534c4d34d34dfe5349840b5087a698ef20b9f2a6f4d34d34dbfa69934d4d34c0f4d31dc37c8ba69a69a64fb534c936ca6981e98ee986f17,0x3d44c1de4ae681bcd90df20ba56d03d3524a64898ce5b86a5c9a3298ee1bd305c5b5a1f29a69a69a69a64a69a60a6989cba95cd53daa494c4d30f044c1de7dd424a66899bc4c5cef6faeea9fb6534d34d34d34d34d34d34d34d324bd51b6929a61f2a537799954fad65337ca69a62e5b35340da9a6489a4d352339254a904896,0xa9b22ecdb4dca69b3ca6992210f4d31dcde2e9a69a69a629a69a08e4929c46d0b86fe952a5a68b4f36a46d511aadb574682607c92492a509dd49b41be4175c1b29a629a6981e98ef2926984eb21bc5e534d9e534d3471c90526c1703d34c779431abeea51b4315a7ab4498cab41737924924a4d34d34d3407b5ab0ad0536f54f,0x4eb6a40d529ab5b59a6b76d74daf6353177bda6d31304c94c94dfe477255a07ca646a1be45d34c4c4c534d0c71210a70d938d1999ed1046a5f9acfb443e530df2982eee1232ce40f4c4c643783b8bca69a69a69a69a69a6a4239248877395057aa098987a69a6849635133789a2beea4db4d068ee8d354a6ad6d609acdb44d37,0x81f29eb23b86f91794d34d34d34c6534c924249752c56308f68188d0e1688a06d45da7ab5b5956b6cd795b03342786a2494c4d30f42983bc918d092f5a266f97953698bc56df53243d03226cea48a63ba6a4654a626f27d4c9355d75281a2e9a69a69a69a69a69a6984730a48c71026261e8530779a750920da266f4c2e1a663,0x1b41479b6414cc35cc68eea176c90d905cdf24a94992cf156807ca63b926f4c5c9263134d34d2103c95538d42386d826b6cd785b00b49adb42345d39d54c8a68983bc9b0d0431b21bc0f905e7f69aaa68919523ba684329a6837a69a03d9545e5492992cd08b9470d8ca63b86f4c55f6b26d05de6a24170f4d34d34d34dbf99a,0x5676b08d4d335bb6bacd829a0caeda19b43b4aa9aac16e72db69b29a61f29a69a66f7794c5e5606ca79236866c9232cc4c0de10ad0c76ad75adeb47c5ab556c87a6986f90905ddd34c640f4d34294d34ce28226abfab3b35df525da58b64174c5346aa2d15cda33691aec3497794da1be8d6ddeda99a98982992203d34d186a5,0xe547794d4a698149d44a9f954d6cd570affa930d27da4b2ed05d32bda9056a44d4cdaa0b5576b18d6a9a9cc6bc2d2bb6899ec5ad971b3d36a9686fb95baa36fe6ca698a69a72aa07ca63b85a34f66a48d4a4357d6ca608f4b61d6c98d19a9b4cb53343682e6f4d34d34d3134d308e47ad6aefaf6a912d279a63b4e069f8d4993,0xd57f5d1520da4bb498695ed2f9a6bb4de69e2d419a9835466ac8d5d1ac1b5986b9ad739af635fc690736236c7cd9c1b4fb6bd6dd8dbb5a626d594b7a66e84d94d30f937ca6ef3b2b252acead2b298bcb96d94f946dded9134d26a5337892b6ab2d5f5be2b4f6556d08da89bdeb643e534c97790905cde4a69921e9a62684d325,0x4c3f654c5689a35746b46d1c66bf8d26c6d3cdb39a5d6dc6da0ca6992ef2120b9bc53515a1513254a248d68ee264a94d300f3799ab4ad6ad7a902d271a57b4b0683ded09475aaeb58c6b5ed795b0a34314682f32a36866d6cdb4db81b72a6c92ce414a63b9bd22ed55da0b52d520a939b40341b35aa4170f4d34d34d34d33757,0x34c3d34c854dd5955bd6557354866936d2c5a5934e0687934c36a699be4f66a0ad475a92b5386a92d5d1ac4b5ab6b72d4ed35db6ca62f2f6b65fe6c1ad8a9b1eb6506ccad9edb3e36ad6d5cd2df6bbdf4dbeda9e2ed9ca5ba8b7686bbfc0b53246437a755ed50a2689f357e683a0d9d9b5434677ab46531de0b2120b87924893,0x13243d098c84ab6517d63546437976a2573523ad4d5acc5e453da2d035434d8a5b2336596cd8d19928f4b21aefa3b76f6f0cdf95bcfb534d34e0b25925]) (by decide+kernel)
def stopd9_1:=stops 12 [0xcd3fbbf0801fa7f77e005e1f006341a088167f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 699 274 [0x22c20c6100707f783e9c07318381c06818337c194e0c47061182f6c82a5c14164129e08af043981ffc0f6607670387806b7082fb817cc0825d8ad5ed6a54d56eda88c38118308bf845ec08bb845cc22de116b078ee08b38433c21961163022be115b06e58115708a98453c2296378228e114300b889f823ec089d844dc6ab67d,0xbfe10098611cf083d13abbad2a984dd7511cb08e38470c237e0462c08338402c07d583ccc1d660e67070580cab0625905ef82e4c15ce0a9b04a990459821dc100607b703b58660d76017ec097e452af2b4ea62b76543c46ec22ce0de236e11b308d7811ab0b88d38315aee08d18467c08cd8465c2326118f08c5810cf086584,0x1bc484c9c090f0907a305c119c23c6120b0903902406423fe00f11fb20de1f660ec721023ee0b9b01546485c11f30361806033b88f793b88c7810f308f58479c23c6100f01f5e0f370761839ac1c260e0f06a5906838477c1bc476c23ae02f8c172e0af7054f8283c13a6412b6095708e981708b7043d8201c0f76076f201afc,0x9ad0afbfa6a247e8c0fbb079d83b3c1cde0e1b005f382e8c15f60aab04b19045d821fc101607bf206cb00c1644aaeab46a52b7554123b091b9dc378919848bc0b89158295a1e0244e11223240a1193021ee108f080983edc1d960385c05cf82a9c012be0773038981b1c0c0e004c7277121f022f60486c8439c21e206f38485c,0x2607c703698184c24fe127b093b80f052702678855c567d7dfd1512730937849ac24ce122308ff811970887d8498c3b88358408c1f7e0f3f0769839cc24be0de24b6125701c3e41a160caf062d82fac174e0aff05578494c249e124b02e050984259c117e0883040781f0c0eee8c06cf2060f09238490c192d1078204cb11ab,0x45ec3b8257e12bb083c470c8440c256e00eef06f03f1c8389c1abe00b4b084acc20ab704ed825bc00cae05c4abc7a0c2e052b026984aac24e6126f08df8466c223e10ff095384a8c1f860f43076b839dc253e129b094b84a4c1c460d8f06ad8343c17de0bab058182acc251e128b094384a0c050b8275c132e096b04618221c1,0xc3fc4bac25ce04b1c0939849bc247e0489c2406047bc8471c233e112308838424c20de102707f983f2c1db60e2b06b18338c19660c5f061382ebc157609df04b9801dec0ff0717036b8186c0a5e04d7097184b1c83c4b7c25b607712d70873803e3c25a60de259e8c170a53096581fe0b1e12ab09638499c0258e424d6409618,0x26fb8adab36a59373544c8c25c613330ee1bc4cbc265605c4c9c164d0f0472c23461127088583f3c1e8e0edf073d838bc1b260d67068982fcc17660b07055f8286c13c6099b04bb8231c1116081703e581b6c0c3e0533026dbcadeb3ab9ea26461273093784c7c26361317098984c3c26161307098184bfc25f612f7097984bb,0x12e7210221e407e99073f838cc068b9017ee10ac3050f904bd8232c111e081b03e78447a0c46198]) (by decide+kernel)
def stop_d_9:=(stopd9_0++stopd9_1)
theorem stop_l_9:stopL9 stop_d_9:=(LA stopl9_0 stopl9_1)
def stop_x_9:=toC256 stop_d_9
def stop_d_10:=stops 1 [0x1ff]
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=stop_x_9) (stoph 28 150 [0x2534d34d34d34d34d34d34d34d34d34d34d34d39b59]) stop_cfg stop_l_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 11:=lowSearch stop_B stop_l_10 (by decide+kernel)

def T_raw : Nat := 18374724043691139626
def wit : Circuit := ⟨[⟨.or,[2,5]⟩,⟨.or,[2,3]⟩,⟨.and,[4,6]⟩,⟨.not,[8]⟩,⟨.and,[0,9]⟩,⟨.and,[7,1]⟩,⟨.and,[9,1]⟩,⟨.not,[11]⟩,⟨.and,[10,13]⟩,⟨.or,[12,5]⟩,⟨.and,[15,3]⟩,⟨.and,[4,16]⟩,⟨.or,[17,14]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 11) (p2 := 27) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_128094__k13

theorem PEqualNP.Outside.V_meta_128094__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374724043691139626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374724043691139626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128094__k13.upper, PEqualNP.Outside.V_meta_128094__k13.lower⟩
