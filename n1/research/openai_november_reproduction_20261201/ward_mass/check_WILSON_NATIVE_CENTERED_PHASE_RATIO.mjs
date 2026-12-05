import {readFileSync} from 'node:fs';
const inp=JSON.parse(readFileSync(process.argv[2],'utf8')), out=[];
for(const r of inp.records){
 const S=BigInt(r.scale), P=x=>x.map(BigInt), plus=(u,v)=>[u[0]+v[0],u[1]+v[1]], neg=u=>[-u[1],-u[0]], sub=(u,v)=>plus(u,neg(v));
 const fd=(a,b)=>b<0n?fd(-a,-b):a/b-(a%b<0n?1n:0n), cd=(a,b)=>-fd(-a,b);
 const sort=x=>x.sort((a,b)=>a<b?-1:a>b?1:0), mul=(u,v)=>{const z=sort(u.flatMap(a=>v.map(b=>a*b)));return [fd(z[0],S),cd(z[3],S)]};
 const div=(u,v)=>{if(v[0]<=0n&&v[1]>=0n)throw Error('denominator zero');const z=sort(u.flatMap(a=>v.map(b=>fd(S*a,b))));const w=sort(u.flatMap(a=>v.map(b=>cd(S*a,b))));return[z[0],w[3]]};
 const add3=(a,b,c)=>plus(plus(a,b),c), twice=u=>[2n*u[0],2n*u[1]];
 const [a,b,c,d,e,f,V]=r.rawI.map(P),[A,B,C,D,E,F,Vd]=r.rawB.map(P);
 const p=twice(sub(mul(b,c),mul(a,d))), delta=neg(twice(plus(mul(e,b),mul(f,a))));
 const dp=twice(sub(plus(mul(B,c),mul(b,C)),plus(mul(A,d),mul(a,D))));
 const dd=neg(twice(add3(mul(E,b),mul(e,B),plus(mul(F,a),mul(f,A)))));
 const dq=div(sub(mul(dp,delta),mul(p,dd)),mul(delta,delta));
 if(dq[0]<=0n&&dq[1]>=0n)throw Error('slope crossed zero');
 out.push({case:r.physicalCase,axis:r.axis,P:p.map(String),delta:delta.map(String),ratioSlope:dq.map(String),display:dq.map(x=>Number(x)/Number(S)),scale:r.scale});
}
console.log(JSON.stringify(out));
