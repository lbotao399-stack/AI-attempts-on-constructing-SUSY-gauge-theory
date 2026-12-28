// Literal free overlap same-site first gauge response, transverse trace diagnostic.
// Native antihermitian color generator factored out. No physical scalar integral claim.
// D1 follows divided difference of sign H, Dinv=1-i gamma.s/(omega+b).
function traceAt(N,shift){
 let S=[],C=[];for(let i=0;i<N;i++){let p=-Math.PI+(i+.5)*2*Math.PI/N;S[i]=Math.sin(p);C[i]=Math.cos(p);}
 let sum=0,zero=0;for(let i=0;i<N;i++)for(let j=0;j<N;j++)for(let l=0;l<N;l++){
  let s1=S[i],s2=S[j],s3=S[l],c1=C[i],bbase=3-c1-C[j]-C[l],sbase=s1*s1+s2*s2+s3*s3;
  for(let t=0;t<N;t++){
   let tt=(t+shift)%N,s4=S[t],sp4=S[tt],b=bbase-C[t],bp=bbase-C[tt],ss=sbase+s4*s4,ssp=sbase+sp4*sp4;
   let w=Math.sqrt(b*b+ss),wp=Math.sqrt(bp*bp+ssp);
   let u=b<0?(w-b)/ss:1/(w+b),up=bp<0?(wp-bp)/ssp:1/(wp+bp);
   let d=(sbase+s4*sp4)*u*up,rx=s1*u,rpx=s1*up;
   sum+=4/(w+wp)*(c1*(1+d-2*rx*rpx)-s1*(rx+rpx));
   zero+=2/w*(c1*(1+ss*u*u-2*rx*rx)-2*s1*rx);
  }
 }
 let n=N**4,k=2*Math.PI*shift/N;
 return [N,shift,k,sum/n,zero/n,(sum-zero)/n/k**2];
}
for(let N of [16,32,64]) for(let kdiv of [4,8,16,32])if(N%kdiv===0)console.log(traceAt(N,N/kdiv));
