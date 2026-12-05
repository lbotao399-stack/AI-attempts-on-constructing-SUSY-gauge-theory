// Exact graph cut/count and heavy Wilson spectral algebra checks.
const ids=n=>Array.from({length:n},(_,i)=>i);let tests=0,good=0,k3=0;
function ck(x,msg){if(!x)throw Error(msg);tests++;}
for(let n=2;n<=5;n++){
 const x=ids(n).map(i=>i*i+2*i),N=3*x.at(-1);
 const E=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)E.push([a,b]);
 const deg=ids(n).fill(0),cut=ids(n-1).fill(0),val=E.map(()=>0);let weight=0;
 function enumG(j,nker){
  if(j===E.length){
   const k=val.reduce((a,b)=>a+b,0);
   ck(weight===cut.reduce((r,a,i)=>r+a*(x[i+1]-x[i]),0),"weighted length equals total cut flux");
   if(deg[0]%2===0||deg[n-1]%2===0||deg.slice(1,-1).some(a=>a%2))return;
   ck(cut.every(x=>x%2===1),"odd at each cut");
   if(cut.some(x=>x<3))return;
   good++;
   ck(weight>=3*x.at(-1),"all cuts force length");
   if(k===3){ck(E.every(([j,l],i)=>val[i]===0||j===0&&l===n-1),"three edges all direct");k3++;}
   return;
  }
  const [a,b]=E[j];
  for(let k=0;k<=nker;k++){val[j]=k;deg[a]+=k;deg[b]+=k;weight+=k*(x[b]-x[a]);for(let i=a;i<b;i++)cut[i]+=k;enumG(j+1,nker-k);for(let i=a;i<b;i++)cut[i]-=k;weight-=k*(x[b]-x[a]);deg[a]-=k;deg[b]-=k;}
 }
 enumG(0,8);
 ck(N>2*x.at(-1),"AP other route is longer");
}
const fake=[3,1,3],widths=[2,17,2];ck(fake.reduce((s,a,i)=>s+a*widths[i],0)<3*widths.reduce((a,b)=>a+b,0),"end degrees alone do not work");
for(let a=0;a<=20;a++)for(let b=0;b<=20;b++)for(let c=0;c<=20;c++){
 // h_i=a_i/10, rescale W by 100 and w by 10.
 const v=a+b+c,w=5+v,W=100+w*w+20*v-(a*a+b*b+c*c);
 ck(2*W-50*w===10*v+4*(a*b+b*c+c*a),"actual heavy Wilson dispersion identity");
 ck(2*W-50*w>=10*v,"positive dispersion lower");
}
console.log({exactChecks:tests,admissibleGraphs:good,directThreeEdgeGraphs:k3});
