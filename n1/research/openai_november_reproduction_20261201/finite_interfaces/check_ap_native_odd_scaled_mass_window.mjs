import assert from "node:assert/strict";
const p=1013,mod=x=>((x%p)+p)%p;
function pow(x,k){let y=1;while(k){if(k%2)y=mod(y*x);x=mod(x*x);k=Math.floor(k/2);}return y;}
function inv(x){assert.notEqual(mod(x),0);return pow(mod(x),p-2);}
const I=[1,0,0,0], QI=[0,1,0,0],QJ=[0,0,1,0],QK=[0,0,0,1], Id=I.slice(1).map((_,a)=>I.slice(1).map((_,b)=>+(a===b)));
const cj=q=>[q[0],...q.slice(1).map(x=>mod(-x))];
function qm(u,v){const [a,b,c,d]=u,[e,f,g,h]=v;return [a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e].map(mod)}
const adj=q=>[QI,QJ,QK].map((_,a)=>[QI,QJ,QK].map(v=>qm(qm(q,v),cj(q))[a+1]));
let tests=0;const ok=b=>{assert.ok(b);tests++};
const e=(a,b)=>{assert.equal(a,b);tests++};
const ne=(a,b)=>{assert.notEqual(a,b);tests++};
for(const u of [I,QI,QJ,QK])for(const v of [I,QI,QJ,QK]){
 const Au=adj(u),Av=adj(v);
 for(let a=0;a<3;a++)for(let b=0;b<3;b++){
 e(Au[a][b],a===b?Au[a][a]:0);e(mod(Au[a][a]*Av[a][b]),mod(Av[a][b]*Au[b][b]));
 }
}
e(qm(qm(qm(QI,QJ),cj(QI)),cj(QJ))[0],p-1);
function dense(m){const n=m.length; const a=m.map((row,i)=>row.concat(row.map((_,j)=>+(i===j))));
 for(let j=0;j<n;j++){let k=j;while(k<n&&a[k][j]===0)k++;assert.ok(k<n);[a[j],a[k]]=[a[k],a[j]];
 const di=inv(a[j][j]);for(let l=j;l<2*n;l++)a[j][l]=mod(a[j][l]*di);
 for(let i=0;i<n;i++)if(i!==j&&a[i][j]){const z=a[i][j];for(let l=j;l<2*n;l++)a[i][l]=mod(a[i][l]-z*a[j][l]);}}
 return a.map(row=>row.slice(n));
}

const j=45; ok(mod(j*j)===p-1);
const X=3,n=X*3,half=inv(2), h=2*n;
const id=n=>Array.from({length:n},(_,a)=>Array.from({length:n},(_,b)=>+(a===b)));
const zero=n=>id(n).map(r=>r.map(()=>0));
const tr=m=>m.map((_,i)=>m.map(r=>r[i]));
const mm=(a,b)=>{const z=zero(a.length);for(let i=0;i<a.length;i++)for(let k=0;k<a.length;k++)if(a[i][k])for(let l=0;l<a.length;l++)z[i][l]=mod(z[i][l]+a[i][k]*b[k][l]);return z};
const pp=(a,b)=>a.map((r,i)=>r.map((x,k)=>mod(x+b[i][k])));
const mmC=(a,c)=>a.map(r=>r.map(x=>mod(x*c)));
function S(q){
 const T=zero(n);for(let x=0;x<X;x++){const A=adj(q[x]);for(let i=0;i<3;i++)for(let k=0;k<3;k++)T[3*x+i][3*((x+1)%X)+k]=A[i][k];}
 const TT=tr(T), b=pp(mmC(id(n),2),mmC(pp(T,TT),-half)), B=tr(dense(b));
 const p0=mmC(pp(T,mmC(TT,-1)),half), P=mmC(p0,j), PH=mmC(tr(p0),-j);
 const L=id(h),LH=id(h),D=zero(h);
 for(let i=0;i<n;i++)for(let k=0;k<n;k++){L[i+n][k]=P[i][k];LH[i][k+n]=PH[i][k];D[i][k]=b[i][k];D[i+n][k+n]=B[i][k];}
 const H=mm(mm(LH,D),L), J=zero(h);
 for(let i=0;i<n;i++){J[i][n+i]=1;J[n+i][i]=1;}
 const chk=mm(mm(tr(H),J),H);
 for(let i=0;i<h;i++)for(let k=0;k<h;k++)e(chk[i][k],J[i][k]);
 return H;
}
function til(t,u){const B=inv(1+t*t+u*u);return [0,mod((1-t*t-u*u)*B),mod(2*t*B),mod(2*u*B)];}
const F=S([I,I,I]);
const shift=a=>(a+n)%h;
function pair(A,r,s){let c=0;for(const i of r)for(const k of s)c=mod(c+A[shift(i)][k]);return c;}

let root=0;for(let z=1;z<p;z++)if(mod(z*z*5)===26)root=z;
if(!root)throw Error('sqrt 26/5 absent');
const Fhalf=zero(h);
for(let a=0;a<h;a++)for(let b=0;b<h;b++){
 let qa=a%n,qb=b%n; const p0=(a<n)===(b<n)&&qa%3===qb%3?inv(3):0;
 Fhalf[a][b]=mod(p0+inv(root)*(F[a][b]+ +(a===b)-2*p0));
}
for(let a=0;a<h;a++)for(let b=0;b<h;b++)e(mm(Fhalf,Fhalf)[a][b],F[a][b]);
const FhInv=dense(Fhalf);

const E=id(h).map((row,a)=>row.map((_,b)=>{
 const x=Math.floor((a%n)/3),y=Math.floor((b%n)/3);
 return +((a<n)===(b<n)&&a%3===b%3&&((x+y)%X)===0);
}));
const je=zero(h);for(let a=0;a<h;a++)je[a][shift(a)]=1;
const eqm=(A,B)=>{for(let a=0;a<A.length;a++)for(let b=0;b<A.length;b++)e(A[a][b],B[a][b]);};
eqm(mm(E,E),id(h));eqm(mm(E,je),mm(je,E));
const H1=[I,QI,I], U=til(1,2), H2=[U,til(2,1),cj(U)];
const H3=[U,QI,cj(U)];
const L1=adj(qm(qm(H1[0],H1[1]),H1[2])),L2=adj(qm(qm(H2[0],H2[1]),H2[2]));
const Br=pp(mm(L1,L2),mmC(mm(L2,L1),-1));
ok(Br.some(r=>r.some(Boolean)));
for(const raw of [[I,I,I],H1,H2,H3]){
 const x=S(raw),sx=mm(mm(E,x),E);
 eqm(tr(x),sx); // S=S^dagger and spatial reversal acts as real conjugation.
 const T=zero(n);for(let a=0;a<X;a++){const A=adj(raw[a]);for(let b=0;b<3;b++)for(let c=0;c<3;c++)T[3*a+b][3*((a+1)%X)+c]=A[b][c];}
 const R=E.slice(0,n).map(r=>r.slice(0,n));
 eqm(mm(mm(R,T),R),tr(T)); 
}
eqm(tr(Fhalf),mm(mm(E,Fhalf),E));
const uA=S(H1),uB=S(H2),uC=S(H3);
const common=[F,F,uA,uB,uA,F,F,F,uA,uB,uA,F];
const asymmetric=[F,F,uA,uB,uA,F,F,F,uC,uB,uC,F];
const outside=S([til(2,1),QJ,I]);
const breaking=[F,F,outside,uA,outside,F,F,F,outside,uA,outside,F];
function measured(Fs,t,checkPal,checkSpace){
 let M=id(h);for(let d=1;d<Fs.length;d++)M=mm(Fs[(t+d)%Fs.length],M);
 M=mm(mm(Fhalf,M),Fhalf);
 const G=dense(pp(id(h),M)),Mt=tr(M),Gt=tr(G);
 if(checkPal)for(let d=1;d<Fs.length;d++)eqm(Fs[(t+d)%Fs.length],Fs[(t+Fs.length-d)%Fs.length]);
 if(checkSpace&&checkPal){eqm(Mt,mm(mm(E,M),E));eqm(Gt,mm(mm(E,G),E));}
 const rows=Id.map((_,i)=>[i,n+i]);const C=Id.map((_,i)=>Id.map((_,j)=>pair(G,rows[i],rows[j])));
 if(checkSpace&&checkPal)for(let i=0;i<3;i++)for(let k=0;k<3;k++){e(C[i][k],C[k][i]);e(C[i][k],i===k?1:0);}
 return [C[1][2],mod(-C[0][2]),C[0][1]];
}
const both=[measured(common,0,true,true),measured(common,6,true,true)];
const third=[F,uA,uB,uA,F,uA,uB,uA,F,uA,uB,uA];
const atOneThird=[measured(third,0,true,true),measured(third,4,true,true)];
// Native state and projected same-clock vector can be nonzero when only one symmetry holds.
const spaceOnly=measured(asymmetric,0,false,true);
const timeOnly=measured(breaking,0,true,false);
ok(spaceOnly.some(Boolean));ok(timeOnly.some(Boolean));


const remoteA=third.slice();remoteA[2]=outside;
const remoteB=remoteA.slice();remoteB[6]=uC;
function productTape(tape,t){
 let M=id(h);for(let d=1;d<tape.length;d++)M=mm(tape[(t+d)%tape.length],M);
 return mm(mm(Fhalf,M),Fhalf);
}
const sub=(a,b)=>pp(a,mmC(b,-1));
function localTapeDelta(tape,t,changed,after){
 let left=Fhalf,right=Fhalf,d=(changed-t+tape.length)%tape.length;
 ok(d!==0);
 for(let k=1;k<d;k++)right=mm(tape[(t+k)%tape.length],right);
 for(let k=tape.length-1;k>d;k--)left=mm(left,tape[(t+k)%tape.length]);
 return mm(mm(left,sub(after,tape[changed])),right);
}
const readings=[];
for(const t of [0,4]){
 const M0=productTape(third,t),M1=productTape(remoteA,t),M2=productTape(remoteB,t);
 const d1=localTapeDelta(third,t,2,outside),d2=localTapeDelta(remoteA,t,6,uC);
 eqm(sub(M1,M0),d1);eqm(sub(M2,M1),d2);
 const G0=dense(pp(id(h),M0)),G2=dense(pp(id(h),M2));
 const diff=sub(G2,G0),bySlot=mmC(mm(mm(G2,pp(d1,d2)),G0),-1);
 eqm(diff,bySlot);
 const projected=[pair(diff,[1,n+1],[2,n+2]),mod(-pair(diff,[0,n],[2,n+2])),pair(diff,[0,n],[1,n+1])];
 const target=measured(remoteB,t,false,false);
 projected.forEach((x,k)=>e(x,target[k]));readings.push(projected);
}
ok(readings.some(r=>r.some(Boolean)));

const pairZero=()=>[zero(h),zero(h)], mJet=(A,B)=>[mm(A[0],B[0]),pp(mm(A[1],B[0]),mm(A[0],B[1]))];
const plusJet=(A,B)=>A.map((M,i)=>pp(M,B[i]));
const minusJet=(A,B)=>A.map((M,i)=>sub(M,B[i]));
const jet=(A)=>[A,zero(A.length)];
function SinvJet(A){
 const B=dense(A[0]);return [B,mmC(mm(mm(B,A[1]),B),-1)];
}
function SJ(q){
 const T=zero(n);for(let x=0;x<X;x++){const A=adj(q[x]);for(let i=0;i<3;i++)for(let k=0;k<3;k++)T[3*x+i][3*((x+1)%X)+k]=A[i][k];}
 const TT=tr(T), b=pp(mmC(id(n),2),mmC(pp(T,TT),-half)), B=dense(b);
 const p0=mmC(pp(T,mmC(TT,-1)),half), P=mmC(p0,j), PH=mmC(tr(p0),-j);
 const L=id(h),LH=id(h),D=zero(h),D1=zero(h),C=mmC(mm(B,B),-1);
 for(let i=0;i<n;i++)for(let k=0;k<n;k++){
   L[i+n][k]=P[i][k];LH[i][k+n]=PH[i][k];D[i][k]=b[i][k];D[i+n][k+n]=B[i][k];
   D1[i][k]=+(i===k);D1[i+n][k+n]=C[i][k];
 }
 const out=[mm(mm(LH,D),L),mm(mm(LH,D1),L)];
 eqm(out[0],S(q));
 // Differentiate exact CAR relation H^T J H=J.
 eqm(pp(mm(mm(tr(out[1]),je),out[0]),mm(mm(tr(out[0]),je),out[1])),zero(h));
 return out;
}
const JF=SJ([I,I,I]), JA=SJ(H1), JB=SJ(H2), JC=SJ(H3), JD=SJ([til(2,1),QJ,I]);
const meanP=id(h).map((row,a)=>row.map((_,b)=>((a<n)===(b<n)&&a%3===b%3)?inv(3):0));
const oscP=sub(id(h),meanP), DF=JF[1], DFosc=mm(mm(oscP,DF),oscP);
// In the rank-three nonconstant color/spatial modes H is a determinant-one
// two-by-two matrix. Cayley-Hamilton gives H^(1/2)=(H+1)/sqrt(trace H+2).
const spinTrace=mod(DFosc[0][0]+DFosc[n][n]); // trace in coordinate has 2/3 nonconstant weight.
const traceOsc=mod(spinTrace*3*inv(2));
const meanD=meanP.map((r,i)=>r.map(x=>mod((i<n?half:-half)*x)));
const Dhalf=pp(meanD,pp(mmC(DFosc,inv(root)),mmC(mm(oscP,Fhalf),-traceOsc*inv(2*root*root))));
eqm(pp(mm(Fhalf,Dhalf),mm(Dhalf,Fhalf)),DF);
eqm(mm(mm(E,Dhalf),E),tr(Dhalf)); // physical reflection for source halves too.
const Jhalf=[Fhalf,Dhalf];
function jetTape(tape,t){
 let K=Jhalf;
 for(let d=1;d<tape.length;d++)K=mJet(tape[(t+d)%tape.length],K);
 return mJet(Jhalf,K);
}
const Jthird=[JF,JA,JB,JA,JF,JA,JB,JA,JF,JA,JB,JA];
const JR=Jthird.slice();JR[2]=JD;JR[6]=JC;
const derivOutputs=[];
function blade(A){return [pair(A,[1,n+1],[2,n+2]),mod(-pair(A,[0,n+0],[2,n+2])),pair(A,[0,n],[1,n+1])];}
for(const t of [0,4]){
 const A=jetTape(Jthird,t), B=jetTape(JR,t);
 const [X0,X1]=SinvJet(plusJet(jet(id(h)),A)),[Y0,Y1]=SinvJet(plusJet(jet(id(h)),B));
 const direct=[sub(Y0,X0),sub(Y1,X1)];
 const Delta=minusJet(B,A), fact=mJet(mJet([Y0,Y1],Delta),[X0,X1]).map(x=>mmC(x,-1));
 direct.forEach((x,i)=>eqm(x,fact[i]));
 // Independent derivative of (I+M)G=I on both real-history fixtures.
 eqm(pp(mm(pp(id(h),B[0]),Y1),mm(B[1],Y0)),zero(h));
 eqm(pp(mm(pp(id(h),A[0]),X1),mm(A[1],X0)),zero(h));
 [X0,X1].forEach((x,i)=>blade(x).forEach(y=>e(y,0)));
 derivOutputs.push(blade(Y1));
}
ok(derivOutputs.some(r=>r.some(Boolean)));
console.log({tests,referenceDerivatives:[0,0,0],derivOutputs,modulus:p});
