const tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const mul=(A,B)=>A.map(r=>tr(B).map(c=>r.reduce((x,v,i)=>x+v*c[i],0n)));
const I=[[1n,0n],[0n,1n]];
let n=0;
for(let k=-30n;k<=30n;k++)for(let p=1n;p<=20n;p++){
// G_D=(I+K), skew K; all real 2 x 2 works exactly.
const D0=[[1n,-k],[k,1n]], d=1n+k*k;
const A0=[[1n+p*d,-k],[k,1n]], Aadj=[[1n,k],[-k,1n+p*d]],q=1n+p*d+k*k;
const G0=Aadj.map(r=>r.map(x=>d*x));
// I-P compression of Re G_A = I + p(1+p)(Q G_A (1-P))^* .. .
if(G0[1][1]*q!==q*q+p*(1n+p)*G0[0][1]**2n)throw Error("direct miss");
if(p*G0[0][0]>q)throw Error("terminal Re cap");
// Double quaternionic pair contact determinant square-root multiplies by the one-pair affine factor.
for(let s=0n;s<=10n;s++){const shifted=[[A0[0][0],A0[0][1]],[A0[1][0],A0[1][1]+s*d]];
if(shifted[0][0]*shifted[1][1]-shifted[0][1]*shifted[1][0]!==q+s*G0[1][1])throw Error("affine contact");
n++;}
}
console.log(n);