#include "NEPSchlogl.h"
using namespace juce;





juce::Array<double> string2array(String str)
{
 
  juce::Array<double> output;

  if (str.contains(";"))
  {
     juce::Array<double> keys;
    StringArray strarr;
    strarr.addTokens(str, ";", "");
    //for (auto & s : strarr)
    for (int pos=0; pos<strarr.size(); pos++)
    {
      if (pos>2)
        break;
      //std::string s = strarr.getReference(pos).toStdString();
      keys.add(atof(strarr.getReference(pos).toUTF8()));
    }
    if (keys.size() != 3)
    {
      throw std::runtime_error("Array must have exactly 3 elements.");
    }

    double low = keys[0];
    double high = keys[1];
    int n = static_cast<int>(keys[2]);
    if (n < 2)
    {
      throw std::runtime_error("Number of points must be at least 2.");
    }

    bool uselogScale = false;
    if (strarr.size() == 4)
    {
      uselogScale = (strarr[3] == "log") || (strarr[3] == "Log") || (strarr[3] == "LOG");
    }

    if (uselogScale && (low <= 0. || high <= 0.))
    {
      throw std::runtime_error("Logarithmic scale requires positive low and high values for interval");
    }

    
    for (int i=0; i<n; i++)
    {
      double ii = static_cast<double>(i);
      double val;
      if (uselogScale)
        val = low * std::pow(10.0, ii*(std::log10(high)-std::log10(low) ) / (n-1) );
      else
        val = low + ii * (high - low) / (n - 1);
      output.add(val);
   }
  }
  else
  {
    StringArray strarr;
    strarr.addTokens(str, ",", "");
    for (auto & s : strarr)
    {
      output.add(atof(s.toUTF8()));
    }
  }

  return output;
}






// constructor
NEPSchlogl::NEPSchlogl() : simul(Simulation::getInstance())
{
  if (simul == nullptr)
    LOGWARNING("Simulation pointer init. to null pointer");
}

// destructor
NEPSchlogl::~NEPSchlogl()
{
}






void NEPSchlogl::setConfig(std::map<String, String> configs)
{
  for (auto& [key, val] : configs)
  {
    //cout << "key, val : " << key << " " << val << endl;
    juce::var myvar(val);
 
  if (key == "iterations")
  {
    try
    {
        nIterations = std::atoi(val.toUTF8());
    }
    catch (const std::exception&)
    {
        initializationOK = false;
    }
  }
  else if (key == "points")
  {
    try
    {
        nPoints = std::atoi(val.toUTF8());
    }
    catch (const std::exception&)
    {
        initializationOK = false;
    }
  }
  else if (key == "theta")
  {
    theta = string2array(val);
  }
  else if (key == "detectConvergence")
  {
    int ival;
    try
    {
      ival = std::atoi(val.toUTF8());
    }
    catch (const std::exception&)
    {
      initializationOK = false;
    }
    detectConvergence = (ival != 0);
  }
  else if (key == "checkpoints")
  {
    try
    {
      checkpoints = std::atoi(val.toUTF8());
    }
    catch (const std::exception&)
    {
      initializationOK = false;
    }
  }
  else if (key == "kd")
  {
    kd = string2array(val);
  }
  else if (key == "dtau")
  {
    try
    {
        dtau = std::atof(val.toUTF8());
    }
    catch (const std::exception&)
    {
        initializationOK = false;
    }
  }
  else if (key == "alpha")
  {
    try
    {
        alpha = std::atof(val.toUTF8());
    }
    catch (const std::exception&)
    {
        initializationOK = false;
    }
  }
  else if (key == "actionThreshold")
  {
    try
    {
        action_threshold = val;
    }
    catch (const std::exception&)
    {
        initializationOK = false;
    }
  }
  else if (key == "outputdir")
  {
    outputdir = val.toStdString();   
  }
  else if (key == "msolvePath")
  {
    msolvePath = val;   
  }
   else if (key == "adaptiveStepDescent")
  {
    int ival;
    try
    {
      ival = std::atoi(val.toUTF8());
    }
    catch (const std::exception&)
    {
      initializationOK = false;
    }
    adaptiveStepDescent = (ival != 0);
  }
}

  for (auto & t: theta)
  {
    if (t < 0.)
    {
      initializationOK = false;
      LOGWARNING("Theta values must be positive. Please check config file.");
    }
  }
  for (auto & k: kd)
  {
    if (k < 0.)
    {
      initializationOK = false;
      LOGWARNING("Kd values must be positive. Please check config file.");
    }
  }
  
  // set some basic NEP configs
  NEP::getInstance()->Niterations->setValue(nIterations);
  NEP::getInstance()->nPointsUI->setValue(nPoints);
  NEP::getInstance()->useGradientDescentAscent->setValue(true);
  //NEP::getInstance()->initialConditions->setValueAtIndex(3); 
  NEP::getInstance()->customInitialConditionFile->setValue("tempIC.csv");
  NEP::getInstance()->dtau->setValue(dtau);
  NEP::getInstance()->alpha->setValue(alpha);
  NEP::getInstance()->GDAdetectConvergence->setValue(detectConvergence);
  NEP::getInstance()->GDAcheckpoints->setValue(checkpoints);
  NEP::getInstance()->adaptiveStepDescent->setValue(adaptiveStepDescent);
  NEP::getInstance()->action_threshold->setValue(action_threshold); 
  NEP::getInstance()->gdaWindowSize = windowsize; 
  Settings::getInstance()->pathToMSolve->setValue(msolvePath);

  if (!initializationOK)
    LOGWARNING("Error in NEPSchlogl config file. Please check parameters.");


  // check
  /*cout << "theta = ";
  for (auto & t : theta)
    cout << t << " ";
  cout << endl;
  cout << "kd = ";
  for (auto & k : kd)
    cout << k << " ";
  cout << endl;
*/

  // create pairs of [theta, kd]

  {
    const juce::ScopedLock sl(lock);
    thetakdpairs.clear();
    for (auto & t : theta)
    {
      for (auto & k : kd)
      {
        thetakdPair p;
        p.theta = t;
        p.kd = k;
        thetakdpairs.add(p);
      }
    }
  }

  simID = 0;
  low2high = true;
  nepHasError = false;

  metadatafile  = outputdir + "/metadata.csv";
  logfilename  = outputdir + "/log-error.txt";

  //cout << "thetakd pairs size = " << thetakdpairs.size() << endl;

}





void NEPSchlogl::startStudy()
{
  
  if (!initializationOK)
  {
    LOGWARNING("NEPSchlogl study not started due to config file errors.");
    return;
  }

  logerrorfile.open(logfilename.c_str(), ios::out | ios::trunc);
  ofs_metadata.open(metadatafile.c_str(), ios::out | ios::trunc);

  ofs_metadata << "simID,theta,kd,low2high,filename,steadyStatesOK,nepOK" << endl;

  // make this class listen to NEP and SteadyState instances
  //simul->steadyStatesList->addAsyncSteadyStateListener(this);
  simul->addAsyncSimulationListener(this);
  NEP::getInstance()->addAsyncNEPListener(this);

  proceedToNextThetaKd();
}





void NEPSchlogl::finishStudy()
{
  //simul->steadyStatesList->removeAsyncSteadyStateListener(this);
  logerrorfile.close();
  ofs_metadata.close();
  simul->removeAsyncSimulationListener(this);
  NEP::getInstance()->removeAsyncNEPListener(this);
}


void NEPSchlogl::updateThetaKd()
{
  
  if (thetakdpairs.size() == 0)
  {
    LOG("No more theta-kd pairs to study. NEPSchlogl study finished.");
    finishStudy();
    JUCEApplication::getInstance()->systemRequestedQuit();
    return;
  }
  
  // get first pair of theta and kd
  thetakdPair firstpair = thetakdpairs.getFirst();

  {
    const juce::ScopedLock sl(lock);
    thetakdpairs.remove(0);
  }

  // set entity inflows according to theta
  for (auto & se : simul->entities)
  {
    se->creationRate = firstpair.theta; 
    se->entity->creationRate->setValue(firstpair.theta);
  }

  // set diffusion reaction according to kd
  for (auto & sr : simul->reactions)
  {
    if (sr->reactants.size() == 1 && sr->products.size() == 1) // diffusion reaction
    {
      double barrier = -1.* std::log(firstpair.kd);
      sr->energy = barrier;
      sr->reaction->energy->setValue(barrier);
    }
  }

  current_theta = firstpair.theta;
  current_kd = firstpair.kd;

  cout << "theta, kd = " << current_theta << ", " << current_kd << endl;
  
}


void NEPSchlogl::requestSteadyStateCalculation()
{
  simul->steadyStatesList->computeSteadyStates();
}



void NEPSchlogl::proceedToNextThetaKd()
{
  if (low2high)
  {
    // update theta and kd values
    updateThetaKd();

    // request steady state calculation for current theta-kd pair
    requestSteadyStateCalculation();
  }
  else
  {
    launchOneGDA();
  }
}


//bool NEPSchlogl::arrangeSteadyStates()
int NEPSchlogl::arrangeSteadyStates()
{
  // copy steady states from SteadyStateslist 
  stableSteadyStates.clear();
  saddleSteadyStates.clear();
  int c=-1;
  for (auto & ss : simul->steadyStatesList->arraySteadyStates)
  {
    c++;
    State state = ss.state;
    SchloglSteadyState ssst;
    ssst.X1 = state.getUnchecked(0).second; 
    ssst.X2 = state.getUnchecked(1).second; 
    ssst.stabilityOrder = ss.positiveEigenVal;
    ssst.positionInList = c;
    if (ssst.stabilityOrder == 0) // reject bi-saddle points
      stableSteadyStates.add(ssst);
    else if (ssst.stabilityOrder == 1) // reject bi-saddle points
      saddleSteadyStates.add(ssst);
    
    //for (auto & p : state)
  //  {
  //    cout << "sst order :" << ss.positiveEigenVal << ". Entity " << p.first->name << " concentration = " << p.second << "\t";
  //  }
  //  cout << endl;
  }

  /*cout << "Stable steady states :" << endl;
  for (auto & ss : stableSteadyStates)
  {
    cout << "X1 = " << ss.X1 << ", X2 = " << ss.X2 << ", stability order = " << ss.stabilityOrder << endl;
  }
  cout << "Saddle steady states :" << endl;
  for (auto & ss : saddleSteadyStates)
  {
    cout << "X1 = " << ss.X1 << ", X2 = " << ss.X2 << ", stability order = " << ss.stabilityOrder << endl;
  } 
*/

   // find low-low and high-high stables states
  int lowlow = -1;
  int highhigh = -1;
  double minC = 999999.;
  double maxC = 0.;
  for (int i=0; i<stableSteadyStates.size(); i++)
  {
    double sumC = stableSteadyStates.getUnchecked(i).X1 + stableSteadyStates.getUnchecked(i).X2;
    if (sumC > maxC)
    {
      highhigh = i;
      maxC = sumC;
    }
    if (sumC < minC)
    {
      lowlow = i;
      minC = sumC;
    }
  }

  //cout << "low-low = " << lowlow << endl;
  //cout << "high-high = " << highhigh << endl;

  // find symmetric steady states
  juce::Array<std::pair<int, int>> symmetricStablePairs;
  juce::Array<std::pair<int, int>> symmetricSaddlePairs;
  for (int i=0; i<stableSteadyStates.size(); i++)
  {
    for (int j=i+1; j<stableSteadyStates.size(); j++)
    {
      if (std::abs(stableSteadyStates[i].X1 - stableSteadyStates[j].X2) < 1e-4 &&
          std::abs(stableSteadyStates[i].X2 - stableSteadyStates[j].X1) < 1e-4)
      {
        symmetricStablePairs.add(std::make_pair(i, j));
      }
    }
  }
  for (int i=0; i<saddleSteadyStates.size(); i++)
  {
    for (int j=i+1; j<saddleSteadyStates.size(); j++)
    {
      if (std::abs(saddleSteadyStates[i].X1 - saddleSteadyStates[j].X2) < 1e-4 &&
          std::abs(saddleSteadyStates[i].X2 - saddleSteadyStates[j].X1) < 1e-4)
      {
        symmetricSaddlePairs.add(std::make_pair(i, j));
      }
    }
  }


  

  // sanity check
  /*cout << "symmetric stable points : " << endl;
  for (auto& pair : symmetricStablePairs)
  {
    cout << pair.first << " " << pair.second << endl;
  }
  cout << "symmetric saddle points : " << endl;
  for (auto& pair : symmetricSaddlePairs)
  {
    cout << pair.first << " " << pair.second << endl;
  }
*/
  // keep high X2 steady states
  juce::Array<SchloglSteadyState> trimmedStableSteadyStates;
  juce::Array<SchloglSteadyState> trimmedSaddleSteadyStates;

  trimmedStableSteadyStates.add(stableSteadyStates[lowlow]);
  trimmedStableSteadyStates.add(stableSteadyStates[highhigh]);
  for (auto & p : symmetricStablePairs)
  {
    if (stableSteadyStates[p.first].X2 > stableSteadyStates[p.second].X2)
    {
      trimmedStableSteadyStates.add(stableSteadyStates[p.first]);
    }
    else
    {
      trimmedStableSteadyStates.add(stableSteadyStates[p.second]);
    }
  }
  for (auto & p : symmetricSaddlePairs)
  {
    if (saddleSteadyStates[p.first].X2 > saddleSteadyStates[p.second].X2)
    {
      trimmedSaddleSteadyStates.add(saddleSteadyStates[p.first]);
    }
    else
    {
      trimmedSaddleSteadyStates.add(saddleSteadyStates[p.second]);
    }
  }


  /*cout << "Trimmed Stable steady states :" << endl;
  for (auto & ss : trimmedStableSteadyStates)
  {
    cout << "X1 = " << ss.X1 << ", X2 = " << ss.X2 << ", stability order = " << ss.stabilityOrder << endl;
  }
  cout << "Trimmed Saddle steady states :" << endl;
  for (auto & ss : trimmedSaddleSteadyStates)
  {
    cout << "X1 = " << ss.X1 << ", X2 = " << ss.X2 << ", stability order = " << ss.stabilityOrder << endl;
  } */

  stableSteadyStates = trimmedStableSteadyStates;
  saddleSteadyStates = trimmedSaddleSteadyStates;

  // sort steady states according to X1 + X2
  std::sort(stableSteadyStates.begin(), stableSteadyStates.end(), [](const SchloglSteadyState &a, const SchloglSteadyState &b) {
    return a.X1 + a.X2 < b.X1 + b.X2;
  });
  std::sort(saddleSteadyStates.begin(), saddleSteadyStates.end(), [](const SchloglSteadyState &a, const SchloglSteadyState &b) {
    return a.X1 + a.X2 < b.X1 + b.X2;
  });

  /*cout << "Trimmed and sorted Stable steady states :" << endl;
  for (auto & ss : stableSteadyStates)
  {
    cout << "X1 = " << ss.X1 << ", X2 = " << ss.X2 << ", stability order = " << ss.stabilityOrder << endl;
  }
  cout << "Trimmed and sorted Saddle steady states :" << endl;
  for (auto & ss : saddleSteadyStates)
  {
    cout << "X1 = " << ss.X1 << ", X2 = " <<  ss.X2 << ", stability order = " << ss.stabilityOrder << endl;
  }
*/

  //bool steadyStatesOK = true;
  int steadyStatesStatus = -1;
  if (stableSteadyStates.size() == 3 && saddleSteadyStates.size() == 2)
  {
    steadyStatesStatus = 1; // bistable
  }
  else if (stableSteadyStates.size() == 2)
  {
    steadyStatesStatus = 0; // not bistable
  }
  else
  {
    steadyStatesStatus = -1; // issue
  }

  /*if (stableSteadyStates.size() != 3)
  {
    steadyStatesOK = false;
    LOGWARNING("NEPSchlogl study : number of kept stable steady states is not equal to 3. Skipping this gradient descent.");
    return steadyStatesOK;
  }
  if (saddleSteadyStates.size() != 2)
  {
    steadyStatesOK = false;
    LOGWARNING("NEPSchlogl study : number of kept saddle steady states is not equal to 2. Study will not be continued.");
  } */


  return steadyStatesStatus;
  
}



void NEPSchlogl::writeCustomIC(const bool low2high)
{
  // write custom initial condition file for NEP
  std::ofstream icfile("tempIC.csv", std::ios::out | std::ios::trunc);
  if (!icfile.is_open())
  {
    LOGWARNING("Could not open tempIC.csv for writing. NEP study will not be continued.");
    updateInternalParameters();
    proceedToNextThetaKd();
    return;
  }

  // write header
  for (auto & se : simul->entities)
  {
    icfile << se->name << ",";
  }
  for (int i=0; i<simul->entities.size(); i++)
  {
    string comma = (i == simul->entities.size() - 1) ? "" : ",";
    icfile << "p_" << simul->entities.getUnchecked(i)->name << comma;
  }
  icfile << std::endl;


  // normally this case should already be avoided by the arrangeSteadyStates() function, but we check again
  // in order to avoid seg faults here
  if (stableSteadyStates.size() != 3 || saddleSteadyStates.size() != 2)
  {
    LOGWARNING("NEPSchlogl study : number of kept stable steady states is not equal to 3 or number of kept saddle steady states is not equal to 2. Study will not be continued.");
    icfile.close();
    updateInternalParameters();
    proceedToNextThetaKd();
    return;
  }

  // write initial condition as stable1 --> saddle1 --> saddle2 --> stable3
  if (low2high)
  {
    icfile << stableSteadyStates[0].X1 << "," << stableSteadyStates[0].X2 << ",0.,0." << std::endl;
    icfile << saddleSteadyStates[0].X1 << "," << saddleSteadyStates[0].X2 << ",0.,0." << std::endl;
    icfile << saddleSteadyStates[1].X1 << "," << saddleSteadyStates[1].X2 << ",0.,0." << std::endl;
    icfile << stableSteadyStates[2].X1 << "," << stableSteadyStates[2].X2 << ",0.,0." << std::endl;
  }
  else
  {
    icfile << stableSteadyStates[2].X1 << "," << stableSteadyStates[2].X2 << ",0.,0." << std::endl;
    icfile << saddleSteadyStates[1].X1 << "," << saddleSteadyStates[1].X2 << ",0.,0." << std::endl;
    icfile << saddleSteadyStates[0].X1 << "," << saddleSteadyStates[0].X2 << ",0.,0." << std::endl;
    icfile << stableSteadyStates[0].X1 << "," << stableSteadyStates[0].X2 << ",0.,0." << std::endl;
  }

  icfile.close();
}

void NEPSchlogl::launchOneGDA()
{
  // set start SST and endSST of NEP according to results of steady state calculation
  // set initial trajectory accordingly
  //bool canContinue = arrangeSteadyStates();
  cout << "Launche ONE GDA" << endl;

  if (low2high)
    steadyStateStatus = arrangeSteadyStates();
  
 // bool manualSkipping = false;
  /*
  if (steadyStateStatus == 1)
  {
    steadyStateStatus = -1;
    manualSkipping = true;
  }
  */

  // find a way to pass an outputfile name to NEP
  if (steadyStateStatus == 1) // bistable
  {
      int start = low2high ? 0 : 2;
      int end = low2high ? 2 : 0;
      
      NEP::getInstance()->sst_stable->setValue(stableSteadyStates[start].positionInList);
      NEP::getInstance()->sst_stable2->setValue(stableSteadyStates[end].positionInList);

      cout << "startSST --> endSST = " << stableSteadyStates[start].positionInList;
      cout << " --> " << stableSteadyStates[end].positionInList << endl;

      // custom initial condition
      NEP::getInstance()->initialConditions->setValueAtIndex(3); 
      writeCustomIC(low2high);

      // outputfile filename
      //outputfile = "./gda/simID-" + to_string(simID) + "_theta_" + to_string(current_theta) + "_kd_" + to_string(current_kd) + (low2high ? "_low-high" : "_high-low") + ".csv";
      outputfile = outputdir + "/simID-" + to_string(simID) + "_theta_" + to_string(current_theta) + "_kd_" + to_string(current_kd) + (low2high ? "_low-high" : "_high-low") + ".csv";
      NEP::getInstance()->setCustomOutputFilename(outputfile);

      // reset dtau value
      NEP::getInstance()->dtau->setValue(dtau);

      // launch one gradient descent ascent
      NEP::getInstance()->startDescent->trigger();
      
  }
  else if (steadyStateStatus == 0) // not bistable
  {
    int start = low2high ? 0 : 1;
    int end = low2high ? 1 : 0;
      
    NEP::getInstance()->sst_stable->setValue(stableSteadyStates[start].positionInList);
    NEP::getInstance()->sst_stable2->setValue(stableSteadyStates[end].positionInList);

    cout << "startSST --> endSST = " << stableSteadyStates[start].positionInList;
    cout << " --> " << stableSteadyStates[end].positionInList << endl;

    // straight line initial condition for NEP
    NEP::getInstance()->initialConditions->setValueAtIndex(0); 

    // outputfile filename
    outputfile = outputdir + "/simID-" + to_string(simID) + "_theta_" + to_string(current_theta) + "_kd_" + to_string(current_kd) + (low2high ? "_low-high" : "_high-low") + ".csv";
    NEP::getInstance()->setCustomOutputFilename(outputfile);

    // reset dtau value
    NEP::getInstance()->dtau->setValue(dtau);

    // launch one gradient descent ascent
    NEP::getInstance()->startDescent->trigger();
  }
  else
  {
   // if (manualSkipping)
    //{
   //   logerrorfile << "Manually skipping case for theta = " << current_theta << ", kd = " << current_kd << endl;
    //}
    //else
   // {
      logerrorfile << "Steady states issue for theta = " << current_theta << ", kd = " << current_kd;
      logerrorfile << ". Trimmed stable steady states = " << stableSteadyStates.size() << ", ";
      logerrorfile << "trimmed saddle steady states = " << saddleSteadyStates.size() << endl;
   // }
    

    saveToMetadata();

    // proceed to next theta-kd pair
    updateInternalParameters();
    proceedToNextThetaKd();
  }
  
}



void NEPSchlogl::saveToMetadata()
{
  if (!ofs_metadata.is_open())
    return;

  ofs_metadata << simID << "," << current_theta << "," << current_kd << "," << low2high;
  ofs_metadata << "," << outputfile << "," << steadyStateStatus << "," << !nepHasError << endl;
}


void NEPSchlogl::updateInternalParameters()
{
  simID++;
  low2high = !low2high;
  nepHasError = false;
}


void NEPSchlogl::newMessage(const NEP::NEPEvent &ev)
{
  
  switch (ev.type)
  {   
    case NEP::NEPEvent::WILL_START:
    {
      
    }
  break;

    case NEP::NEPEvent::NEWSTEP:
    {
    }
  break;

  case NEP::NEPEvent::NOISY:
    {
      logerrorfile << " detected in gradient descent ascent for theta = ";
      logerrorfile << current_theta << ", kd = " << current_kd;
      logerrorfile << (low2high ? ". Mode low --> high" : " Mode high --> low") << endl;
    }
  break;

    case NEP::NEPEvent::ERROR:
    {  
      string s = low2high ? ". Mode low --> high" : " Mode high --> low";
      logerrorfile << "Error in gradient descent ascent for theta = " << current_theta << ", kd = " << current_kd << s << endl; 
      nepHasError = true;
      //saveToMetadata(true, false);
      //simID++;
      //low2high = !low2high;
      //proceedToNextThetaKd();   
    }
  break;
      
    case NEP::NEPEvent::FINISHED:
    {
      //cout << "received NEPEvent::FINISHED" << endl;
      saveToMetadata();
      // reset some variables
      //simID++;
      //low2high = !low2high;
      //nepHasError = false;
      updateInternalParameters();

      // update theta and kd values
      proceedToNextThetaKd();
    }
  break;
      
  } // end switch
}



void NEPSchlogl::newMessage(const Simulation::SimulationEvent &ev)
{
	switch (ev.type)
	{
	case Simulation::SimulationEvent::UPDATEPARAMS:
	{
    //cout << "received SimulationEvent::UPDATEPARAMS" << endl;
		// launch next gradient descent ascent
    launchOneGDA();
	}
	case Simulation::SimulationEvent::WILL_START:
	{
	}
	break;

	case Simulation::SimulationEvent::STARTED:
	{
	}
	break;

	case Simulation::SimulationEvent::NEWSTEP:
	{
	}
	break;

	case Simulation::SimulationEvent::NEWGILLESPIE_STEP:
	{
	}
	break;

	case Simulation::SimulationEvent::NEWRUN:
	{
	}
	break;

	case Simulation::SimulationEvent::FINISHED:
	{
	}

	} // end switch
}