// Exact B02 proof ingredients; does not replace actual compact conditional Laplace analysis.
let checks=0; const ck=x=>{if(!x)throw Error("check "+checks);checks++;};
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const rat=(x,y=1n)=>{x=BigInt(x); y=BigInt(y); if(y<0n){x=-x;y=-y;} if(!y)throw Error("zero denominator");const g=gcd(x,y);return [x/g,y/g];};
const add=(x,y)=>rat(x[0]*y[1]+x[1]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>rat(x[0]*y[0],x[1]*y[1]),div=(x,y)=>rat(x[0]*y[1],x[1]*y[0]),eq=(x,y)=>x[0]===y[0]&&x[1]===y[1];
const zero=rat(0), dot=(a,b)=>a.reduce((s,x,i)=>add(s,mul(x,b[i])),zero);
const ed=Array.from({length:24},(_,i)=>{const x=Math.floor(i/3),a=i%3;return [x,x^(1<<a),a];});
const grad=ed.map(([x,y])=>Array.from({length:7},(_,j)=>rat(Number(x===j+1)-Number(y===j+1))));
const cols=Array.from({length:7},(_,j)=>grad.map(g=>g[j]));
const L=cols.map(x=>cols.map(y=>dot(x,y)));
const solve=(rhs)=>{const aug=L.map((a,i)=>[...a,rhs[i]]);for(let i=0;i<7;i++){
 const piv=aug[i][i];ck(piv[0]>0n);aug[i]=aug[i].map(t=>div(t,piv));
 for(let j=0;j<7;j++)if(j!==i){const v=aug[j][i];aug[j]=aug[j].map((r,k)=>sub(r,mul(v,aug[i][k])));}
}return aug.map(a=>a[7]);};
const trans=[];
for(let i=0;i<2;i++){const B=ed.map(([x,y,a])=>rat(Number(x===(1<<i)&&y===0&&a===i)));const u=solve(cols.map(c=>dot(c,B)));const P=B.map((x,e)=>sub(x,dot(grad[e],u)));cols.forEach(c=>ck(eq(dot(c,P),zero)));ck(eq(dot(B,P),dot(P,P)));
 ck(eq(add(P[i],P[(1<<i)*3+i]),rat(1)));trans.push(P);}
const C=trans.map(u=>trans.map(v=>dot(u,v)));ck(C[0][0][0]>0n);ck(C[1][1][0]>0n);ck(eq(C[0][1],C[1][0]));
ck(eq(div(C.reduce((a,r)=>add(a,dot(r,r)),zero),rat(27)),rat(1181,31104)));
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const G=[];
for(const p of perms)for(let s=0;s<8;s++){
 const inv=p.reduce((v,k,i)=>v+p.slice(i+1).filter(j=>j<k).length,0);
 const signs=p.map((_,i)=>s>>i&1?-1n:1n);
 if(signs.reduce((a,b)=>a*b,1n)*(inv%2?-1n:1n)===1n)G.push(p.flatMap((j,i)=>[0,1,2].map(k=>k===j?signs[i]:0n)));
}
ck(G.length===24);
for(let i=0;i<9;i++){
 ck(G.reduce((z,r)=>z+r[i],0n)===0n);
 for(let j=0;j<9;j++)ck(G.reduce((z,r)=>z+r[i]*r[j],0n)=== (i===j?8n:0n));}
const qGram=(a,b,h)=>{
 const C0=a*a-b*b,S0=2n*a*b,D=a*a+b*b;
 const [x,y,z]=h;
 return [(D-C0)*y+S0*z,(D-C0)*z-S0*y,(D-C0)*z+S0*x,(D-C0)*x-S0*z];
};
for(let a=1n;a<=14n;a++)for(let b=1n;b<=11n;b++)for(let t=0n;t<=100n;t++){
 const h=[3n*t-10n,4n*t+21n, 8n*t*t-1n], [x,y,z]=h;
 const D=a*a+b*b, v=qGram(a,b,h);
 ck(v.reduce((s,e)=>s+e*e,0n)===4n*b*b*D*(x*x+y*y+2n*z*z));
}
console.log(checks+" exact sparse-transverse, adjoint-Haar moments, and native winding-energy checks; C="+C.map(row=>row.map(x=>x.join("/")).join(",")).join(";"));

