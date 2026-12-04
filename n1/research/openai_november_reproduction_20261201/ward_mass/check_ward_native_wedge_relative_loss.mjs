const n=4;let rng=74932841,checks=0,strict=0;
const rnd=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng>>>8;};
const det=(a,b,c,d)=>a*d-b*c;
const wedge=(a,b)=>a.flatMap((x,i)=>b.slice(i+1).map((y,j)=>x*y-a[i+1+j]*b[i]));
const gram=(a,b,w)=>{const d=(x,y)=>x.reduce((z,v,i)=>z+w[i]*v*y[i],0n);return det(d(a,a),d(a,b),d(b,a),d(b,b));};
const cross=(a,b,c,d,w)=>{const dot=(x,y)=>x.reduce((z,v,i)=>z+w[i]*v*y[i],0n);return det(dot(a,c),dot(a,d),dot(b,c),dot(b,d));};
const den=100n;const run=(u,v,x,y,r)=>{
 const fullW=r.map(()=>den),w2=r.flatMap((a,i)=>r.slice(i+1).map(b=>den**2n-a*b));
 const du=gram(u,v,fullW)-gram(u,v,r),dv=gram(x,y,fullW)-gram(x,y,r);
 const e=cross(u,v,x,y,fullW)-cross(u,v,x,y,r);
 const [uu,xx]=[wedge(u,v),wedge(x,y)];
 const q=(a,b)=>a.reduce((z,c,i)=>z+w2[i]*c*b[i],0n);
 if(du<0n||dv<0n||e!==q(uu,xx)||du!==q(uu,uu)||dv!==q(xx,xx)||e*e>du*dv)throw Error("native wedge determinant certificate");
 if(u===x&&v===y&&e*e!==du*dv)throw Error("sharpness at identical histories");
 checks+=6;
};
for(let k=0;k<4096;k++){
 const z=()=>Array.from({length:n},()=>BigInt(rnd()%33-16)),r=Array.from({length:n},()=>BigInt(rnd()%101));
 const [u,v,x,y]=[z(),z(),z(),z()];run(u,v,k%7===0?u:x,k%7===0?v:y,r);
}
const e=[1n,0n,0n,0n],f=[0n,1n,0n,0n];run(e,f,e,f,[90n,100n,100n,100n]);
if(cross(e,f,e,f,[90n,100n,100n,100n])!==9000n)throw Error("rank-one 10% loss");
console.log(checks+' exact wedge loss/source Gram checks');
