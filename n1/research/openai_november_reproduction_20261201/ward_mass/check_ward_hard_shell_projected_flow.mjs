let seed=0xb3bc3421,n=0;const next=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;const z=()=>BigInt((next()>>>9)%17)-8n;const pos=()=>BigInt((next()>>>11)%19)+1n;const sum=a=>a.reduce((x,y)=>x+y,0n);
for(let t=0;t<4096;t++){
 const N=2+t%5,I=Array.from({length:N},(_,i)=>i),a=I.map(pos),b=I.map(pos),q=I.map(()=>I.map(z)),K=I.map(i=>I.map(j=>q[i][j]+q[j][i])),A=sum(a),B=sum(b);
 const dd=I.map(i=>b[i]*A-a[i]*B), aa=I.map(i=>a[i]*B);
 const f=(v,w)=>sum(I.map(i=>sum(I.map(j=>v[i]*K[i][j]*w[j]))));
 if(f(b,b)*A*A-f(a,a)*B*B!==2n*f(aa,dd)+f(dd,dd))throw new Error("paired likelihood");
 n++;
 const features=I.map(()=>[z(),z(),z()]),w=[[2n,-1n,1n],[-1n,3n,-3n],[1n,-3n,-1n]],jj=[0,1,2];
 const k=I.map(i=>I.map(j=>sum(jj.map(k=>sum(jj.map(l=>features[i][k]*w[k][l]*features[j][l]))))));
 const vec=v=>jj.map(k=>sum(I.map(i=>v[i]*features[i][k])));
 const sf=(v1,v2)=>sum(jj.map(k=>sum(jj.map(l=>v1[k]*w[k][l]*v2[l]))));
 const at=I.map(i=>a[i]*A),tang=I.map(i=>a[i]*z()),d0=sum(tang),u=I.map(i=>tang[i]*A-a[i]*d0);
 const f2=(v1,v2)=>sum(I.map(i=>sum(I.map(j=>v1[i]*k[i][j]*v2[j]))));
 if(f2(at,u)!==sf(vec(at),vec(u)))throw new Error("projection");
 n++;
}
console.log(n+" exact paired likelihood and projected tangent checks passed");
