let checks=0,small=0;
for(let w=0;w<=12;w++)for(let dA=2;dA<10;dA++)for(let dB=2;dB<11;dB++){
 const t=dA+w+dB;
 for(let m=0;m<=10;m++)for(let v=0;v<=m;v++)for(let a=0;a<=5;a++)for(let b=0;b<=5;b++){
  const nA=m+2*a,nB=m+2*b;
  if(!(nA%2&&nB%2&&nA>=3&&nB>=3))continue;
  const long=m+v+2*a+2*b, L=(m-v)*t+v*(dA+dB)+2*a*dA+2*b*dB;
  if(m===1){
   if(a<1||b<1||long<5+v||L<3*t-(2+v)*w)throw Error('double self defect');
   small++;
  }else if(v>0){
   if(long<4||L<m*t-v*w)throw Error('dressed through edge');
  }else if(a+b>0){
   if(long<5||L<3*t+2*Math.min(dA,dB))throw Error('dressed self');
  }else if(m<3||L!==m*t||long!==m)throw Error('flat direct');
  checks++;
 }
}
if(small===0)throw Error('omitted one-cross fixture');
// Eligible growing island ranks and distinct temporal endpoint sum.
for(let K=1;K<=128;K++){
 const H=4n**BigInt(K),G=(4n*H-4n)/3n;
 if(G>=2n*H)throw Error('geometric support sum');
 if(24*K!==2*4*3*K)throw Error('full support dimension');
 checks+=2;
}

console.log({checks,small});
