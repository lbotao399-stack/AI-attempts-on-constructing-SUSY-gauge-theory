import assert from 'node:assert/strict';
let k=0;const eq=(x,y)=>{assert.deepStrictEqual(x,y);k++;},ok=x=>{assert(x);k++;};
for(let N=36;N<=480;N++)for(let b=8;b<=16;b++){
 let M=1;while(b*M*2<=N)M*=2;
 ok(b*M<=N);ok(2*b*M>N);ok(M>=2);
 for(let j=1;j<M;j*=2){ok(b*j<=Math.floor(N/2));ok(2*b*j<=N);}
 ok((2*b*M)**4>=N**4);
}
const Q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const g=(x,y)=>y?g(y,x%y):x<0n?-x:x;const d=g(a,b);return [a/d,b/d];};
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d),mul=([a,b],[c,d])=>Q(a*c,b*d),sub=(a,[c,d])=>add(a,[-c,d]);
const lt=([a,b],[c,d])=>a*d<b*c;
eq(sub(mul(Q(4),Q(16,9)),Q(4)),Q(28,9));
for(let p=2;p<20;p++){
 const iq=Q(p-1,p);
 const global=mul(Q(28,9),iq), local=sub(mul(Q(64,9),iq),Q(4));
 eq(sub(global,local),mul(Q(4),sub(Q(1),iq)));ok(lt(local,global));
}
const qdot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0n);
const qmul=([a,b,c,d],[e,f,g,h])=>[a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e];
const qconj=([a,b,c,d])=>[a,-b,-c,-d];
const vectors=[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,1,-1],[1,1,0,-1],[1,-2,1,0]].map(x=>x.map(BigInt));
for(const x of vectors)for(const y of vectors)eq(qmul(x,qconj(y))[0],qdot(x,y));
const mono=(x,d)=>{if(!d)return [1n];return x.flatMap(a=>mono(x,d-1).map(b=>a*b));};
for(let d=0;d<=5;d++)for(const x of vectors)for(const y of vectors)eq(qdot(mono(x,d),mono(y,d)),qdot(x,y)**BigInt(d));
console.log(k+" exact pure-Wilson reflection and tester checks");
