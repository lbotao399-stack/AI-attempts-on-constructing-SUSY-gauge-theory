"use strict";
const ck=(v,m)=>{if(!v)throw Error(m)};
const p=65537n,mod=x=>((x%p)+p)%p;
const inv=x=>{let y=1n,e=p-2n,b=mod(x);ck(b!==0n,"zero inverse");for(;e;e>>=1n,b=mod(b*b))if(e&1n)y=mod(y*b);return y};
const zero=n=>Array.from({length:n},()=>Array(n).fill(0n));
const mul=(A,B)=>A.map((row,i)=>B[0].map((_,j)=>mod(row.reduce((s,x,k)=>s+x*B[k][j],0n))));
const tr=A=>mod(A.reduce((s,r,i)=>s+r[i],0n));
const inverse=A=>{let n=A.length,M=A.map((r,i)=>[...r,...Array.from({length:n},(_,j)=>i===j?1n:0n)]);
 for(let j=0;j<n;j++){let k=j;while(k<n&&M[k][j]===0n)k++;if(k===n)return null;[M[j],M[k]]=[M[k],M[j]];
  let t=inv(M[j][j]);M[j]=M[j].map(x=>mod(x*t));
  for(let i=0;i<n;i++)if(i!==j){let f=M[i][j];M[i]=M[i].map((v,l)=>mod(v-f*M[j][l]));}
 }return M.map(r=>r.slice(n));
};
const pf=A=>{let n=A.length;if(!n)return 1n;let q=0n;for(let j=1;j<n;j++){
 const ids=Array.from({length:n},(_,i)=>i).filter(i=>i!==0&&i!==j);
 q+=BigInt(j%2?1:-1)*A[0][j]*pf(ids.map(i=>ids.map(k=>A[i][k])));
 }return mod(q);
};
let marks=0,mixture=0,sym=0,tay=0;
const n=8,C=zero(n);
for(let k=0;k<n;k+=2){C[k][k+1]=1n;C[k+1][k]=p-1n;}
const Ps=[[0],[1],[0,1],[1,2],[2,3],[3]].map(S=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j&&S.includes(Math.floor(i/2))?1n:0n)));
for(let sd=1;sd<=37;sd++){
 let K=zero(n);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){K[i][j]=mod(BigInt(sd*(i+2)*(j+3)+i*i+7*j+sd*sd*(i+j+1)));K[j][i]=mod(-K[i][j]);}
 let KI=inverse(K),body=pf(K);if(KI===null){ck(body===0n,"singular body");continue;}ck(body!==0n,"invertible body");
 let G=mul(KI,C);
 for(const P of Ps)for(const Q of Ps){
   const A=mul(C,P),B=mul(C,Q),f=(u,v)=>pf(K.map((r,i)=>r.map((x,j)=>mod(x+u*A[i][j]+v*B[i][j]))));
   const du=mod((f(1n,0n)-f(-1n,0n))*inv(2n)),dv=mod((f(0n,1n)-f(0n,-1n))*inv(2n));
   const duv=mod((f(1n,1n)-f(1n,-1n)-f(-1n,1n)+f(-1n,-1n))*inv(4n));
   const GP=mul(G,P),GQ=mul(G,Q),qu=mod(tr(GP)*inv(2n)),qv=mod(tr(GQ)*inv(2n)),loop=mod(-tr(mul(GP,GQ))*inv(2n));
   ck(du===mod(body*qu)&&dv===mod(body*qv),"first marks");
   ck(duv===mod(body*(qu*qv+loop)),"second marks incl coincident");
   marks++;
 }
}
for(let t=0n;t<=5n;t++)for(let a=-2n;a<=2n;a++)for(let b=-2n;b<=2n;b++)for(let c=-2n;c<=2n;c++)for(let d=-2n;d<=2n;d++){
 let s=5n-t;ck(5n*(t*a*b+s*c*d)-(t*a+s*c)*(t*b+s*d)===t*s*(a-c)*(b-d),"between-chart covariance");
 mixture++;
}
const per=L=>L.length?L.flatMap((x,i)=>per(L.filter((_,j)=>i!==j)).map(r=>[x,...r])):[[]];
let group=[];
for(const pi of per([0,1,2,3])){let ip=0;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(pi[i]>pi[j])ip++;
 for(let mask=0;mask<16;mask++){let ss=Array.from({length:4},(_,i)=>mask>>i&1?-1:1);if(ss.reduce((a,b)=>a*b,1)!==(ip%2?-1:1))continue;group.push([pi,ss]);}
}
ck(group.length===192,"proper hypercubic group");
for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)for(let d=-2;d<=2;d++){
 let h=[a,b,c,d],M=zero(4);
 for(const [pi,ss] of group){let q=pi.map((j,i)=>BigInt(ss[i]*h[j]));for(let i=0;i<4;i++)for(let j=0;j<4;j++)M[i][j]+=q[i]*q[j];}
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)ck(M[i][j]===(i===j?48n*BigInt(a*a+b*b+c*c+d*d):0n),"isotropic moment");
 sym++;
}
for(let h=-3n;h<=3n;h++)for(let a=-2n;a<=2n;a++)for(let b=-2n;b<=2n;b++)for(let c=-2n;c<=2n;c++)for(let d=-2n;d<=2n;d++)for(let e=-2n;e<=2n;e++){
 let f=x=>a+b*x+c*x*x+d*x**3n+e*x**4n;
 ck(f(h)+f(-h)-2n*a-2n*c*h*h===2n*e*h**4n,"symmetric cubic Taylor remainder");tay++;
}
console.log("PASS Pfaffian="+marks+" mixture="+mixture+" hypercubic="+sym+" Taylor="+tay+" total="+(marks+mixture+sym+tay));
