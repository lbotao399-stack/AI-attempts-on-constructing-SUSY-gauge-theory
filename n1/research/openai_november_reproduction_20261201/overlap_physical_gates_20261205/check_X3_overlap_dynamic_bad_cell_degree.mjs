console.log(`${(() => {
const p=65537,m=x=>((x%p)+p)%p;
const mat=(a,b,f)=>Array.from({length:a},(_,i)=>Array.from({length:b},(_,j)=>m(f(i,j))));
const I=n=>mat(n,n,(i,j)=>+(i===j)),tr=A=>mat(A[0].length,A.length,(i,j)=>A[j][i]);
const add=(A,B,s=1)=>mat(A.length,A[0].length,(i,j)=>A[i][j]+s*B[i][j]),sc=(A,s)=>mat(A.length,A[0].length,(i,j)=>s*A[i][j]);
const mul=(A,B)=>mat(A.length,B[0].length,(i,j)=>A[i].reduce((a,x,k)=>a+x*B[k][j],0));
function pow(a,n){let y=1;for(;n;n>>=1){if(n&1)y=m(y*a);a=m(a*a);}return y;}
const inv=x=>pow(m(x),p-2);
function inverse(A){const n=A.length,B=A.map((r,i)=>r.concat(I(n)[i]));let d=1;for(let i=0;i<n;i++){
 let j=i;while(j<n&&!B[j][i])j++;
 if(j===n)return [0,null];if(j!==i){[B[j],B[i]]=[B[i],B[j]];d=m(-d);}
 const a=B[i][i];d=m(d*a);const u=inv(a);
 for(let k=i;k<2*n;k++)B[i][k]=m(B[i][k]*u);
 for(let j=0;j<n;j++)if(j!==i){const v=B[j][i];for(let k=i;k<2*n;k++)B[j][k]=m(B[j][k]-v*B[i][k]);}
 }return [d,B.map(r=>r.slice(n))];}
const dblock=(a,b)=>{const q=inv(m(a*a+b*b));return [[m(a*a*q),m(a*b*q)],[m(-a*b*q),m(a*a*q)]];};
let n=0;function ok(x){if(!x)throw Error("test "+n);n++}
const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
for(let a=0;a<=31;a++)for(let t=1;t<=19;t++){
 const DL=dblock(a,a+2),DH=dblock(t+5,t*3),D=mat(4,4,(i,j)=>i<2&&j<2?DL[i][j]:i>=2&&j>=2?DH[i-2][j-2]:0);
 const Q=mat(2,4,(i,j)=>j===i?3*inv(5):j===i+2?4*inv(5):0),tQ=m(t*inv(23));
 const [det,Fv]=inverse(add(D,sc(mul(tr(Q),Q),tQ)));if(!Fv)continue;
 const R=sc(mul(mul(Q,Fv),tr(Q)),tQ),B=add(I(2),R,-1),re=sc(add(R,tr(R)),inv(2)),Bs=mul(tr(B),B);
 ok(eq(re,add(mul(tr(R),R),sc(Bs,tQ))));
 ok(eq(add(I(2),re,-1),sc(Bs,1+tQ)));
 ok(m(det*inverse(B)[0])===inverse(D)[0]);
 const L=Q.map(r=>r.slice(0,2)),H=Q.map(r=>r.slice(2)),[dH,hI]=inverse(add(DH,sc(mul(tr(H),H),tQ)));if(!hI)continue;
 const Bh=add(I(2),sc(mul(mul(H,hI),tr(H)),tQ),-1), S=add(DL,sc(mul(mul(tr(L),Bh),L),tQ));
 ok(m(dH*inverse(S)[0])===det);
 const l=m(3*inv(5)),dl=sc(DL,inv(m(l*l))), [dd,dI]=inverse(add(dl,sc(Bh,tQ)));if(!dI)continue;
 ok(eq(B,mul(mul(Bh,dI),dl)));
 if(a===0)ok(eq(R,I(2))&&eq(B,sc(I(2),0)));
 const M=add(sc(re,1+tQ),sc(I(2),-tQ));
 const [base,dInv]=inverse(D);if(!dInv)continue;
 const X=add(mul(mul(Q,dInv),tr(Q)),I(2),-1);
 const tau=m(tQ*inv(1+tQ)),Y=sc(mul(tr(X),X),m(tau*tau)),[zr,ZI]=inverse(add(I(2),Y));
 if(ZI)ok(eq(M,mul(Y,ZI)));
}
for(let b=3;b<=61;b++)for(let a=1;a<=20;a++){
 const alpha=inv(b*b), G=m(alpha*alpha), tt=m(a*inv(31));
 const D0=[[m(tt*G),m(tt*alpha)],[m(tt*alpha*(1-G)),m(1+tt*(1-G))]];
 ok(inverse(D0)[0]===m(tt*G));
}
return n;
})()} exact identities`);
