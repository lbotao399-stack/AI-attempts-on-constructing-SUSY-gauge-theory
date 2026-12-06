const p=1009,N=4,mod=x=>(x%p+p)%p;
const inv=x=>{if(!mod(x))throw Error('inverse');let a=mod(x),s=1;for(let k=p-2;k;k>>=1,a=mod(a*a))if(k&1)s=mod(s*a);return s;};
const I=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>+(i===j)));
const plus=(A,B,s=1)=>A.map((r,i)=>r.map((x,j)=>mod(x+s*B[i][j])));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>mod(r.reduce((s,x,i)=>s+x*B[i][j],0))));
const matinv=A=>{const Y=A.map((r,i)=>r.concat(I[i]));for(let i=0;i<N;i++){
 let j=Y.findIndex((r,k)=>k>=i&&r[i]);if(j<0)return null;
 [Y[j],Y[i]]=[Y[i],Y[j]];let t=inv(Y[i][i]);Y[i]=Y[i].map(x=>mod(x*t));
 for(let k=0;k<N;k++)if(k!==i){t=Y[k][i];Y[k]=Y[k].map((x,h)=>mod(x-t*Y[i][h]));}
 }return Y.map(r=>r.slice(N));};
let n=0;const ok=x=>{if(!x)throw Error('exact '+n);++n;};
for(let a=1;a<=28;a++)for(let b=1;b<=29;b++){
 const block=(i,j)=>((i<2)===(j<2));
 const D=I.map((r,i)=>r.map((_,j)=>block(i,j)?mod(a*(i+1)**2+b*(j+1)+17*(i===j)):0));
 const X=I.map((r,i)=>r.map((_,j)=>block(i,j)?0:mod(a*i-b*j+13)));
 const Y=I.map((r,i)=>r.map((_,j)=>block(i,j)?mod((a+b)*(i+2)*(j+1)+3*(i===j)):0));
 const G=matinv(D);if(!G)continue;
 const gxg=mul(mul(G,X),G),G1=gxg.map(r=>r.map(x=>mod(-x)));
 const G2=plus(mul(mul(gxg,X),G),mul(mul(G,Y),G),-1);
 ok(plus(mul(D,G1),mul(X,G)).flat().every(x=>x===0));
 ok(plus(plus(mul(D,G2),mul(X,G1)),mul(Y,G)).flat().every(x=>x===0));
 ok(G1[0][0]===0&&G1[0][1]===0&&G1[1][0]===0&&G1[1][1]===0);
 for(let t=1;t<=7;t++){
  const A=plus(plus(D,X,t),Y,t*t),B=plus(plus(D,X,-t),Y,t*t);
  const g=matinv(A),h=matinv(B);
  ok(!!g===!!h);
  if(g)for(let i=0;i<2;i++)for(let j=0;j<2;j++)ok(g[i][j]===h[i][j]);
 }
}
for(let a=1;a<=20;a++)for(let b=1;b<=20;b++)for(let c=1;c<=14;c++){
 const J=[a,b-a,-b],wt=[a,b,c];
 const tv=Math.abs(J[1]-J[0])+Math.abs(J[2]-J[1]);
 const flux=Math.min(Math.abs(J[0])*wt[0],Math.abs(J[2])*wt[2]);
 ok(flux<=Math.min(wt[0],wt[2])*tv);
 ok(flux<=Math.max(...wt)*tv);
}
console.log(n+" exact accepted crossing-envelope and neutral Cartan Hessian checks");
