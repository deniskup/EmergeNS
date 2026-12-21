#include "NEPModel4.h"
using namespace juce;



double distance(juce::Array<double> a, juce::Array<double> b)
{
  if (a.size() != b.size())
    return 999999.;

  double d=0.;

  for (int k=0; k<a.size(); k++)
  {
    d += (a.getUnchecked(k)-b.getUnchecked(k)) * (a.getUnchecked(k)-b.getUnchecked(k));
  }

  d = std::sqrt(d);
  return d;
}








// constructor
NEPModel4::NEPModel4() : simul(Simulation::getInstance())
{
  if (simul == nullptr)
    LOGWARNING("SImulation pointer init. to null pointer");
}

// destructor
NEPModel4::~NEPModel4()
{
}




juce::Array<double> NEPModel4::string2array(juce::String str)
{
 
  juce::Array<double> output;

  if (str.contains(";"))
  {
     juce::Array<double> keys;
    juce::StringArray strarr;
    strarr.addTokens(str, ";", "");
    for (auto & s : strarr)
    {
      keys.add(atof(s.toUTF8()));
    }
    if (keys.size() < 3)
    {
      throw std::runtime_error("Array must must be formatted correctly, in the form 'xlow;xhigh;npoints[;log]'.");
    }

    // read low and high values
    double low = keys[0];
    double high = keys[1];
    int n = static_cast<int>(keys[2]);
    if (n < 2)
    {
      throw std::runtime_error("Number of points must be at least 2.");
    }

    // log scale ?
    bool uselogScale = false;
    if (strarr.size() == 4)
    {
      uselogScale = (strarr[3] == "log") || (strarr[3] == "Log") || (strarr[3] == "LOG");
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
    juce::StringArray strarr;
    strarr.addTokens(str, ",", "");
    for (auto & s : strarr)
    {
      output.add(atof(s.toUTF8()));
    }
  }

  return output;
}





void NEPModel4::setConfig(std::map<String, String> configs)
{
  for (auto& [key, val] : configs)
  {
    //cout << "key, val : " << key << " " << val << endl;
    if (val == "")
    {
      //cout << "ignoring key " << key << " as val is null" << endl;
      continue;
    }
    if (key.trimStart().startsWith("#"))
    {
      //cout << "ignoring key " << key << endl;
      continue;
    }

    juce::var myvar(val);
 
  if (key == "iterations")
  {
    try
    {
        nIterations = std::atoi(val.toUTF8());
    }
    catch (const std::exception&)
    {
        LOGWARNING("iteration key value format incorrect. Please check config file");
        initializationOK = false;
    }
  }
  if (key == "studyType")
  {
    if (val == "STEADYSTATES")
      studytype = STEADYSTATES; 
    else if (val == "STEADYSTATES_SIMU")
      studytype = STEADYSTATES_SIMU;
    else if (val == "NEP1PATCH")
      studytype = NEP1PATCH;
    else if (val == "NEP1PATCH")
      studytype = NEP1PATCH;
    else if (val == "NEP2PATCH")
      studytype = NEP2PATCH;
  }
  else if (key == "points")
  {
    try
    {
        nPoints = std::atoi(val.toUTF8());
    }
    catch (const std::exception&)
    {
        LOGWARNING("nPoints key value format incorrect. Please check config file");
        initializationOK = false;
    }
  }
  else if (key == "deltaG")
  {
    deltaG = string2array(val);
  }
  else if (key == "kd")
  {
    kd = string2array(val);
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
      LOGWARNING("detectConvergence key value format incorrect. Please check config file");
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
      LOGWARNING("checkpoints key value format incorrect. Please check config file");
      initializationOK = false;
    }
  }
  else if (key == "barrier")
  {
    barr = string2array(val);
  }
  else if (key == "dtau")
  {
    try
    {
      dtau = std::atof(val.toUTF8());
    }
    catch (const std::exception&)
    {
      LOGWARNING("dtau key value format incorrect. Please check config file");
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
      LOGWARNING("alpha key value format incorrect. Please check config file");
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
      LOGWARNING("actionThreshold key value format incorrect. Please check config file");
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
  else if (key == "dGbarrFile")
  {
    file_pairs_dGbarr = val;   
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
  else if (key == "usePrecalculatedSST")
  {
    int ival = std::atoi(val.toUTF8());
    usePrecalculatedSST = (ival != 0);
  }
  else if (key == "precalculatedSSTfile")
  {
    precalculatedSSTfile = val;   
  }
  else if (key == "stepDescentThreshold")
  {
    stepDescentThreshold = val;
  }
  else if (key == "initialConditionNEP")
  {
    initialConditionNEP = std::atoi(val.toUTF8());
  }
  else if (key == "windowSize")
  {
    windowsize = std::atoi(val.toUTF8());
  }
  else if (key == "maxFlips")
  {
    maxflips = std::atoi(val.toUTF8());
  }
  else if (key == "maxFlips")
  {
    maxflips = std::atoi(val.toUTF8());
  }
}

  for (auto & b: barr)
  {
    if (b < 0.)
    {
      initializationOK = false;
      LOGWARNING("Barriers values must be positive. Please check config file.");
    }
  }

  if (initialConditionNEP != 0 && studytype == NEP1PATCH)
  {
    LOG("Forcing initial condition to be straight line for model4 with 1 patch.");
    initialConditionNEP = 0;
  }
 

  
  // set some basic NEP configs
  if (studytype == NEP1PATCH || studytype == NEP2PATCH)
  {
    NEP::getInstance()->Niterations->setValue(nIterations);
    NEP::getInstance()->nPointsUI->setValue(nPoints);
    NEP::getInstance()->useGradientDescentAscent->setValue(true);
    NEP::getInstance()->customInitialConditionFile->setValue("tempIC.csv");
    NEP::getInstance()->dtau->setValue(dtau);
    NEP::getInstance()->alpha->setValue(alpha);
    NEP::getInstance()->GDAdetectConvergence->setValue(detectConvergence);
    NEP::getInstance()->GDAcheckpoints->setValue(checkpoints);
    NEP::getInstance()->action_threshold->setValue(action_threshold); 
    NEP::getInstance()->adaptiveStepDescent->setValue(adaptiveStepDescent);
    NEP::getInstance()->useNoiseForStraightLineIC = false;
    NEP::getInstance()->stepDescentThreshold->setValue(stepDescentThreshold);
    NEP::getInstance()->initialConditions->setValueAtIndex(initialConditionNEP);  
    NEP::getInstance()->gdaWindowSize = windowsize;  
    NEP::getInstance()->gdaMaxFlips = maxflips;  
  }

  if (studytype == STEADYSTATES_SIMU)
  {
    simul->isSpace->setValue(false);
    simul->dt->setValue(0.1);
    simul->totalTime->setValue(10000);
    simul->detectEquilibrium->setValue(true);
    simul->epsilonEq->setValue(1e-8);
    simul->concentrationMode->setValueAtIndex(0);
    simul->gillespieMode->setValue(false);
    for (auto & se : simul->entities)
    {
      se->entity->draw->setValue(true);
    }
  }
  
  Settings::getInstance()->pathToMSolve->setValue(msolvePath);

  //else if (studytype == NEP2PATCH)
  //  NEP::getInstance()->initialConditions->setValueAtIndex(3); 


  if (!initializationOK)
    LOGWARNING("Error in NEPModel4 config file. Please check parameters.");

  // expect kd to have at least one value for EmergeNS to work properly
  if (kd.size()==0)
  {
    kd.add(0.);
  }


  // create pairs of [barrier, deltaG]
  {
    const juce::ScopedLock sl(lock);
    dGbarrpairs.clear();
    if (file_pairs_dGbarr == "")
    {
      for (auto & dg  : deltaG)
      {
        for (auto & b : barr)
        {
          for (auto & k : kd)
          {
            ThermoKinPair p;
            p.deltaG = dg;
            p.barr = b;
            p.kd = k;
            dGbarrpairs.add(p);
          }
        }
      }
    }
    else
    {
      initdGBarrPairsFromCSV();
    }
  }
  
  // init some internal parameters
  simID = 0;
  fromA2B = true;
  nepHasError = false;

  if (studytype == NONE)
  {
    LOGWARNING("Study type not recognized");
    initializationOK = false;
  }

  if (usePrecalculatedSST)
  {
    ifstream test;
    test.open(precalculatedSSTfile.toUTF8());
    if (!test.is_open())
    {
      LOGWARNING("precalculated file: " + precalculatedSSTfile + " cannot be opened. Please check config file.");
      initializationOK = false;
    }
    if (initializationOK)
    {
      loadPrecalculatedSST(precalculatedSSTfile);
    }
  }

  // set core matrix cycle
  cycleMatrix.resize(3,3);
  cycleMatrix(0,0) = -1.;
  cycleMatrix(0,1) = 0.;
  cycleMatrix(0,2) = 1.;
  cycleMatrix(1,0) = 0.;
  cycleMatrix(1,1) = 1.;
  cycleMatrix(1,2) = -1.;
  cycleMatrix(2,0) = 2.;
  cycleMatrix(2,1) = -1.;
  cycleMatrix(2,2) = 0.;

  // output steady states results
  steadyStates.clear();

  // meta data and log file
  metadatafile  = outputdir + "/metadata.csv";
  logfilename  = outputdir + "/log-error.txt";

  // create output directory if it does not exist
  String com = "mkdir -p " + outputdir;
  system(com.toUTF8());

  //LOG("picked study " + String(studytype));

   // sanity check
  for (auto &p : dGbarrpairs)
  {
    cout << "dG = " << p.deltaG << ". barrier = " << p.barr << ". kd = " << p.kd << endl;
  }

 //initializationOK = false;

}


void NEPModel4::initdGBarrPairsFromCSV()
{
  // read input file
  ifstream f;
  f.open(file_pairs_dGbarr.toUTF8());
  if (!f.is_open())
  {
    LOGWARNING("Cannot open file " + file_pairs_dGbarr);
    initializationOK = false;
  }

  //std::vector<std::string>   result;

  // index of barrier, 0 or 1
  int ibarr = -1;
  int ideltaG = -1;
  int ikd = -1;

  // read first line and 'spot which column is barrier, which is deltaG and which is kd
  std::string line;
  std::getline(f,line);
  //cout << "first line :\n" << line << endl;
  std::stringstream          lineStream(line);
  std::string                cell;

  int c=0;
  while(std::getline(lineStream,cell, ','))
  {
    //result.push_back(cell);
    //cout << cell << endl;
    if (cell == "barrier")
      ibarr = c;
    else if (cell == "deltaG")
      ideltaG = c;
    else if (cell == "kd")
      ikd = c;
    c++;
  }

  if (c != 2 && c != 3)
  {
    LOGWARNING("Input csv files with deltaG, varrier and kd must contain 2 or 3 columns. Please check.");
    initializationOK = false;
    return;
  }
  if (ibarr == -1)
  {
    LOGWARNING("No column labeled 'barrier'. Please check.");
    initializationOK = false;
    return;
  }
  if (ideltaG == -1)
  {
    LOGWARNING("No column labeled 'deltaG'. Please check.");
    initializationOK = false;
    return;
  }

  // read rest of the file
  c = 0;
  //cout << "reste of the file" << endl;
  while(std::getline(f,line))
  {
    //cout << line << endl;
    lineStream.str(line);
    lineStream.clear();
    ThermoKinPair pair;
    int c2 = 0;
    while(std::getline(lineStream,cell, ','))
    {
      //result.push_back(cell);
      //cout << c2 << endl;
      if (c2 == ibarr)
      {
        double val;
        try
        {
          val = std::atof(cell.c_str());
        }
        catch (const std::exception&) // i practive atof is pretty convenient with bad formmated string
        // 0.2t3 will become 0.2 in spite of the typo, so most of what I want to catch here
        // will not be. Should rather check string validity with home-made function
        // is_valid_float(cell)
        // and request that cell contains only digitis and '.'
        {
          LOGWARNING("Input csv file error float format at line " + String(c+2));
          initializationOK = false;
          break;
        }
        pair.barr = val;
      }
      else if (c2 == ideltaG)
      {
        double val;
        try
        {
          val = std::atof(cell.c_str());
        }
        catch (const std::exception&)
        {
          LOGWARNING("Input csv file error float format at line " + String(c+2));
          initializationOK = false;
          break;
        }
        pair.deltaG = val;
      }
       else if (c2 == ikd)
      {
        double val;
        try
        {
          val = std::atof(cell.c_str());
        }
        catch (const std::exception&)
        {
          LOGWARNING("Input csv file error float format at line " + String(c+2));
          initializationOK = false;
          break;
        }
        pair.kd = val;
      }
      else
      {
        LOGWARNING("Input csv file error float format at line " + String(c+2));
        initializationOK = false;
        break;
      }
      c2++;
    }
    dGbarrpairs.add(pair);
    c++;
  }
   
  // check
  /*cout << "barr-dG pairs: " << endl;
  for (auto & p : dGbarrpairs)
  {
    cout << p.barr << "\t" << p.deltaG << endl;
  }*/

    //initializationOK = false;
}






void NEPModel4::startStudy()
{
  if (!initializationOK)
  {
    LOGWARNING("NEPModel4 study not started due to config file errors.");
    finishStudy();
    JUCEApplication::getInstance()->systemRequestedQuit();
    return;
  }

  logerrorfile.open(logfilename.c_str(), ios::out | ios::trunc);
  ofs_metadata.open(metadatafile.c_str(), ios::out | ios::trunc);

  if (studytype == STEADYSTATES)
  {
    ofs_metadata << "simID,deltaG,barr,kd" << endl;
  }
  else
  {
    ofs_metadata << "simID,deltaG,barr,kd,fromA2B,filename,steadyStatesOK,nepOK" << endl;
  }
  //ofs_metadata.close();
  //logerrorfile.close();

  // make this class listen to NEP and SteadyState instances
  //simul->steadyStatesList->addAsyncSteadyStateListener(this);
  simul->addAsyncSimulationListener(this);
  NEP::getInstance()->addAsyncNEPListener(this);

  startTime = Time::getMillisecondCounter();

  proceedToNext_dGbarr();
}





void NEPModel4::finishStudy()
{
  //simul->steadyStatesList->removeAsyncSteadyStateListener(this);
  if (studytype == STEADYSTATES || studytype == STEADYSTATES_SIMU)
    saveSteadyStatesToFile();

  // total time of study
  endTime = Time::getMillisecondCounter();
  logerrorfile << "Total time = " << (endTime - startTime)/(1000.*3600.) << "h" << endl;

  logerrorfile.close();
  ofs_metadata.close();
  
  simul->removeAsyncSimulationListener(this);
  NEP::getInstance()->removeAsyncNEPListener(this);
}


bool NEPModel4::update_dGbarr()
{
  
  if (dGbarrpairs.size() == 0)
  {
    LOG("No more deltaG_barrier pair to study. NEPModel4 study finished.");
    finishStudy();
    JUCEApplication::getInstance()->systemRequestedQuit();
    return false;
  }
  
  // get first pair of theta and kd
  ThermoKinPair firstpair = dGbarrpairs.getFirst();
  {
    const juce::ScopedLock sl(lock);
    dGbarrpairs.remove(0);
  }


  // solve for free energies of cycle B
  CycleFreeEnergies fE = solveFreeEnergies(firstpair.deltaG);

  // assign free energies to entities
  for (auto & se : simul->entities)
  {
    if (se->name == "B2" || se->name == "AB2" || se->name == "B'2" || se->name == "A'B'2")
    {
      //se->freeEnergy = fE.e2;
      se->entity->freeEnergy->setValue(fE.e2);
    }
    else if (se->name == "B4" || se->name == "B'4")
    {
      se->entity->freeEnergy->setValue(fE.e4);
      //se->freeEnergy = fE.e4;
      //cout << "updating " << se->name << " : " << fE.e4 <<  endl;
    }
    else if (se->name == "B5" || se->name == "B'5")
    {
      se->entity->freeEnergy->setValue(fE.e5);
      //se->freeEnergy = fE.e5;
      //cout << "updating " << se->name << " : " << fE.e5 <<  endl;
    }
  }

  // set reaction barriers of cycle B and diffusion reactions
  for (auto & sr : simul->reactions)
  {
    bool ok = false;
    // look for B entities in reactants
    for (auto & se : sr->reactants)
    {
      if (se->name == "B5" || se->name == "B4" || se->name == "B'5" || se->name == "B'4")
      {
        ok = true;
        break;
      }
    }
    // same for products
    for (auto & se : sr->products)
    {
      if (se->name == "B5" || se->name == "B4" || se->name == "B'5" || se->name == "B'4")
      {
        ok = true;
        break;
      }
    }
    if (ok)
      sr->reaction->energy->setValue(firstpair.barr);

    if (sr->reactants.size() == 1 && sr->products.size() == 1) // diffusion reaction
    {
      double barrier = -1.* std::log(firstpair.kd); // convert diffusion constant to barrier
      sr->energy = barrier;
      sr->reaction->energy->setValue(barrier);
    }
  
      //sr->energy = firstpair.barr;
  }
  current_dg = firstpair.deltaG;
  current_barr = firstpair.barr;
  current_kd = firstpair.kd;

  return true;
  
}




CycleFreeEnergies NEPModel4::solveFreeEnergies(const double& dg)
{
  Eigen::Vector3d B(dg, dg, dg);
  Eigen::Vector3d X = cycleMatrix.colPivHouseholderQr().solve(B);

  CycleFreeEnergies fe;
  fe.e2 = X(0);
  fe.e4 = X(1);
  fe.e5 = X(2);

  //cout << "Free energies : " << X << endl;

  return fe;
}


bool NEPModel4::isSteadyStateAlreadyIn(Model4SteadyState& sst1, juce::Array<Model4SteadyState>& others)
{
  juce::Array<double> coord1;
  if (studytype == STEADYSTATES_SIMU)
  {
    for (auto & p : sst1.seIDsteadyState)
    {
      coord1.add(p.second);
    }
  }
  else if (studytype == STEADYSTATES)
  {
    for (auto & p : sst1.steadyState.state)
    {
      coord1.add(p.second);
    }
  }


  for (auto & sst_other : others)
  {
    juce::Array<double> coord_other;
    if (studytype == STEADYSTATES_SIMU)
    {
      for (auto & p : sst_other.seIDsteadyState)
      {
        coord_other.add(p.second);
      }
    }
    else if (studytype == STEADYSTATES)
    {
      for (auto & p : sst_other.steadyState.state)
      {
        coord_other.add(p.second);
      }
    }

    
    //cout << "distance = " << distance(coord1, coord_other) << endl;
    //cout << "coord sizes : " << coord1.size() << " vs " << coord_other.size() << endl;
    //for (int k=0; k<coord1.size(); k++)
    //{
    //  cout << coord1.getUnchecked(k) << "\t" << coord_other.getUnchecked(k) << endl;
    //}
    if (distance(coord1, coord_other) < 1e-4)
      return true;
  }
  return false;
}


void NEPModel4::requestSteadyStateSimulation()
{
  ///cout << "--- requestSteadyStateSimulation() ---\t" << initialConditions_sst_simu.size() << endl;
  // Retrieve the next valid initial condition
  
  /*
  juce::Array<float> ic;
  while (initialConditions_sst_simu.size() > 0)
  {
    ic = initialConditions_sst_simu.getFirst();
    initialConditions_sst_simu.remove(0);

    if (ic.size() == simul->entities.size())
      break;

    LOGWARNING("Wrong initial condition format for steady state simulation, skipping.");
  }


  // No valid initial condition found
  if (ic.size() != simul->entities.size())
  {
    //retrieveSteadyStates();
    saveToMetadata(false);
    updateInternalParameters();
    proceedToNext_dGbarr();
    return;
  }

  // set initial condition in simu thread
  int c=0;
  for (auto & se :  simul->entities)
  {
    se->startConcent.setUnchecked(0, ic.getUnchecked(c));
    c++;
  }

  // request simulation thread to start
  //cout << "requestSteadyStateSimulation() : starting simulation" << endl;
  simul->startTrigger->trigger();

  */

  PhasePlane::getInstance()->start->trigger();
}



void NEPModel4::findSteadyStatesUsingSimulations()
{
  //cout << "--- findSteadyStatesUsingSimulations() ---" << endl;
  double high = 10.;
  double low = 0.01;

  initialConditions_sst_simu.clear();

  // check whether Model4 is in 1 patch or in 2 patch
  bool is2patch = false;
  for (auto& se : simul->entities)
  {
    if (se->name.contains("B'") || se->name.contains("A'"))
    {
      is2patch = true;
      break;
    }
  }

  // number of simulations to throw
  int nsim = is2patch ? 4 : 2;
  juce::Array<juce::String> entityNames;
  for (int i=0; i < nsim; i++)
  {
    juce::Array<float> ic;
    for (auto& se : simul->entities)
    {
      if (i==0)
        entityNames.add(se->name);

      if (se->name == "A3" || se->name == "B3" || se->name == "A'3" || se->name == "B'3") // food always start with high values
      {
        ic.add(high);
      }
      else if (se->name == "A'2" || se->name == "A'5" || se->name == "A'4" || se->name == "A'") // core/waste entities of A' cycle
      {
        double c = i < 2 ? high : low;
        ic.add(c);
      }
      else if (se->name == "B'2" || se->name == "B'5" || se->name == "B'4" || se->name == "B'") // core/waste entities of B' cycle
      {
        double c = i >= 2 ? high : low;
        ic.add(c);
      }
      else if (se->name == "A2" ||se->name == "A5" || se->name == "A4" || se->name == "A") // core/waste entities of A cycle
      {
        if (i%2 == 0)
          ic.add(high);
        else
          ic.add(low);
      }
      else if (se->name == "B2" ||se->name == "B5" || se->name == "B4" || se->name == "B") // core/waste entities of B cycle
      {
        if (i%2 != 0)
          ic.add(high);
        else
          ic.add(low);
      }
      else  // remaining entities are cross-products A2B, AB2, A'2B', A'B'2
        ic.add(low); 
      
    }
    initialConditions_sst_simu.add(ic);
  }

  // init multiple runs
  PhasePlane::getInstance()->clearAllRuns();
  for (int i=0; i<nsim; i++)
  {
    juce::String name = "run" + juce::String(i);
    Run * run = new Run(name, entityNames, initialConditions_sst_simu.getUnchecked(i));
    PhasePlane::getInstance()->addRun(run);
  }


  requestSteadyStateSimulation();
  
}



void NEPModel4::requestSteadyStateCalculation()
{
  if (studytype == STEADYSTATES) // ask simu thread to launch msolve
    simul->steadyStatesList->computeSteadyStates();
  else if (studytype == STEADYSTATES_SIMU) // pilote simu thread
    findSteadyStatesUsingSimulations();
}



void NEPModel4::proceedToNext_dGbarr()
{
  //cout << "--- proceedToNext_dGbarr() ---" << endl;
  if (studytype == STEADYSTATES || studytype == STEADYSTATES_SIMU)
  {
    // update barrier and deltaG values
    if (update_dGbarr())
    {
      if (studytype == STEADYSTATES) // request steady state calculation for current theta-kd pair
        requestSteadyStateCalculation();
      else if (studytype == STEADYSTATES_SIMU)
        findSteadyStatesUsingSimulations();
    }
    else  
      return;
  }
  else if (studytype == NEP1PATCH || studytype == NEP2PATCH)
  {
    if (fromA2B)
    {
      // next value of deltaG and barrier
      if  (update_dGbarr())
      {
        // request steady state calculation for current theta-kd pair
        if (usePrecalculatedSST)
        {
          passSteadyStatesToSimulation();
         /* cout << "passSteadyStatesToSimulation success : " << success << endl;
          if (success)
            launchOneGDA();
          else
          {
            saveToMetadata(false);
            updateInternalParameters();
            proceedToNext_dGbarr();
          }
          */
        }
        else
        {
          requestSteadyStateCalculation();
        } 
      }
      else
      {
        return;
      }
    }
    else
    {
      launchOneGDA();
    }
  }
}


bool NEPModel4::arrangeSteadyStates(SteadyStatesIndex& sstIndex)
{
  // check bistability
  int nStable = 0;
  for (auto & sst : simul->steadyStatesList->arraySteadyStates)
  {
    if (sst.isStable)
      nStable ++;
  }

   // find stable steady states dominated by A cycle and B cycle.
  int Adominates = -1;
  int Bdominates = -1;

  //cout << "nstable = " << nStable << endl;

   if (nStable != 2)
  {
    sstIndex.indexA = -1;
    sstIndex.indexB = -1;
    sstIndex.indexSaddle = -1;
    return false;
  }


  for (int i=0; i<simul->steadyStatesList->arraySteadyStates.size(); i++)
  {
    SteadyState sst = simul->steadyStatesList->arraySteadyStates.getUnchecked(i);
    if (!sst.isStable)
      continue;
    double abund_Acycle = 0.;
    double abund_Bcycle = 0.;
    for (auto & pair : sst.state)
    {
      if (pair.first->name == "A2" || pair.first->name == "A5" || pair.first->name == "A4")
        abund_Acycle += pair.second;
      if (pair.first->name == "B2" || pair.first->name == "B5" || pair.first->name == "B4")
        abund_Bcycle += pair.second;
    }

    if (abund_Acycle > abund_Bcycle)
      Adominates = i;
    if (abund_Acycle < abund_Bcycle)
      Bdominates = i;
  }

  //cout << Adominates << "," << Bdominates << endl;
  sstIndex.indexA = Adominates;
  sstIndex.indexB = Bdominates;

  // leave function if one of the two stable steady states is not found
  if (Adominates == -1 || Bdominates == -1)
  {
    return false;
  }

  // calculate abundances A and B in SST where A dominates
  double abundA_high = 0.; double abundB_low = 0.;
  for (auto & se_abund : simul->steadyStatesList->arraySteadyStates.getUnchecked(Adominates).state)
  {
    if (se_abund.first->name=="B2" || se_abund.first->name=="B4" | se_abund.first->name=="B5")
    {
      abundB_low += se_abund.second;
    }
    if (se_abund.first->name=="A2" || se_abund.first->name=="A4" | se_abund.first->name=="A5")
    {
      abundA_high += se_abund.second;
    }
  }

  // calculate abundances A and B in SST where B dominates
  double abundA_low = 0.; double abundB_high = 0.;
  for (auto & se_abund : simul->steadyStatesList->arraySteadyStates.getUnchecked(Bdominates).state)
  {
    if (se_abund.first->name=="A2" || se_abund.first->name=="A4" | se_abund.first->name=="A5")
    {
      abundA_low += se_abund.second;
    }
    if (se_abund.first->name=="B2" || se_abund.first->name=="B4" | se_abund.first->name=="B5")
    {
      abundB_high += se_abund.second;
    }
  }


  // find unique saddle point located within rectangle 
  // (Alow, Blow) , (Alow, Bhigh) , (Ahigh, Bhigh), (Ahigh, Blow)
  juce::Array<int> i_saddle;
  for (int i=0; i<simul->steadyStatesList->arraySteadyStates.size(); i++)
  {
    SteadyState sst = simul->steadyStatesList->arraySteadyStates.getUnchecked(i);
    if (!sst.isStable && !sst.isBorder)
    {
      double a = 0.;
      double b = 0.;
      for (auto & se_abund : sst.state)
      {
        if (se_abund.first->name=="A2" || se_abund.first->name=="A4" | se_abund.first->name=="A5")
          a += se_abund.second;
        if (se_abund.first->name=="B2" || se_abund.first->name=="B4" | se_abund.first->name=="B5")
          b += se_abund.second;
      }
      if (a >= abundA_low && a <= abundA_high && b >= abundB_low && b <= abundB_high)
        i_saddle.add(i);
    }
  }

  if (i_saddle.size() != 1)
  {
    return false;
  }
  sstIndex.indexSaddle = i_saddle.getUnchecked(0);

  
  //cout << "A dominates = " << Adominates << endl;
  //cout << "B dominates = " << Bdominates << endl;
  //cout << "Saddle = " << i_saddle.getUnchecked(0) << endl;

  return true;
  
}



bool NEPModel4::arrangeSteadyStates2PATCH(SteadyStates2PatchIndex& sstIndex)
{
  //cout << "--- arrangeSteadyStates2PATCH() ---" << endl;
  // check bistability
  int nStable = 0;
  for (auto & sst : simul->steadyStatesList->arraySteadyStates)
  {
    if (sst.isStable)
      nStable ++;
  }

  //cout << "nstables = " << nStable << endl;


   if (nStable < 2)
  {
    sstIndex.indexAA = -1;
    sstIndex.indexAB = -1;
    sstIndex.indexBA = -1;
    sstIndex.indexBB = -1;
    sstIndex.indexSaddle = -1;
    cout << "returning false flag 1" << endl;
    return false;
  }

   // find stable steady states dominated by A cycle and B cycle.
  int AA = -1;
  int AB = -1;
  int BA = -1;
  int BB = -1;

  for (int i=0; i<simul->steadyStatesList->arraySteadyStates.size(); i++)
  {
    //cout << "SST #" << i << endl;
    SteadyState sst = simul->steadyStatesList->arraySteadyStates.getUnchecked(i);
    if (!sst.isStable)
      continue;
    double abund_A = 0.;
    double abund_Aprime = 0.;
    double abund_B = 0.;
    double abund_Bprime = 0.;
    for (auto & pair : sst.state)
    {
      //if (i==0)
      //  cout << pair.first->name << "\t" << pair.second << endl;
      if (pair.first->name == "A2" || pair.first->name == "A5" || pair.first->name == "A4")
        abund_A += pair.second;
      if (pair.first->name == "B2" || pair.first->name == "B5" || pair.first->name == "B4")
        abund_B += pair.second;
      if (pair.first->name == "A'2" || pair.first->name == "A'5" || pair.first->name == "A'4")
        abund_Aprime += pair.second;
      if (pair.first->name == "B'2" || pair.first->name == "B'5" || pair.first->name == "B'4")
        abund_Bprime += pair.second;
    }

    //cout << abund_A << "\t" << abund_Aprime << "\t" << abund_B << "\t" << abund_Bprime << endl;

    if (abund_A > abund_B & abund_Aprime > abund_Bprime)
      AA = i;
    if (abund_A < abund_B & abund_Aprime < abund_Bprime)
      BB = i;
    if (abund_A > abund_B & abund_Aprime < abund_Bprime)
      AB = i;
    if (abund_A < abund_B & abund_Aprime > abund_Bprime)
      BA = i;
  }

  sstIndex.indexAA = AA;
  sstIndex.indexAB = AB;
  sstIndex.indexBA = BA;
  sstIndex.indexBB = BB;


  if (AA == -1 || BB == -1)
  {
    //cout << "returning false flag 2" << endl;
    //cout << AA << "," << AB << "," << BA << "," << BB << endl;
    return false;
  }
  

  
  //cout << "AA = " << AA << endl;
  //cout << "AB = " << AB << endl;
  //cout << "BA = " << BA << endl;
 // cout << "BB = " << BB << endl;

  return true;
  
}



bool NEPModel4::writeCustomIC(const bool& fromA2B, 
  const SteadyStatesIndex& index1patch, 
  const SteadyStates2PatchIndex& index2patch)
{
  //simul->steadyStatesList->printSteadyStates();

  // write custom initial condition file for NEP
  std::ofstream icfile("tempIC.csv", std::ios::out | std::ios::trunc);
  if (!icfile.is_open())
  {
    LOGWARNING("Could not open tempIC.csv for writing. NEP study will not be continued.");
    return false;
  }

  // write header, q and p coordinates names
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

  // array of steady states constituing the initial condition
  juce::Array<SteadyState> ssts;

  if (studytype == NEP1PATCH)
  {

    // Bistability assumed to be true in this function, has already been checked before.
    int iA = index1patch.indexA;
    int iB = index1patch.indexB;

    double abundA_high = 0.; double abundB_high = 0.;
    for (int i=0; i<simul->steadyStatesList->arraySteadyStates.size(); i++)
    {
      SteadyState sst = simul->steadyStatesList->arraySteadyStates.getUnchecked(i);
      if (sst.isStable)
      {
        double A, B = 0;
        for (auto & se_abund : sst.state)
        {
          if (se_abund.first->name=="A2" || se_abund.first->name=="A4" | se_abund.first->name=="A5")
            A += se_abund.second;
          if (se_abund.first->name=="B2" || se_abund.first->name=="B4" | se_abund.first->name=="B5")
            B += se_abund.second;
        }
        if (A>abundA_high)
        {
          iA = i;
          abundA_high = A;
        }
        if (B>abundB_high)
        {
          iB = i;
          abundB_high = B;
        }
      }
    }


    if (iA<0 || iB<0)
    {
      return false;
    }

    if (abundA_high<0. || abundB_high<0.)
    {
      return false;
    }

    // get abundance of B in SST where A dominates
    double abundA_low = 0.; double abundB_low = 0.;
    for (auto & se_abund : simul->steadyStatesList->arraySteadyStates.getUnchecked(iA).state)
    {
      if (se_abund.first->name=="B2" || se_abund.first->name=="B4" | se_abund.first->name=="B5")
      {
        abundB_low += se_abund.second;
      }
    }

    // get abundance of A in SST where B dominates
    for (auto & se_abund : simul->steadyStatesList->arraySteadyStates.getUnchecked(iB).state)
    {
      if (se_abund.first->name=="A2" || se_abund.first->name=="A4" | se_abund.first->name=="A5")
        abundA_low += se_abund.second;
    }



    // get saddle point located within rectangle (must be unique)
    // (Alow, Blow) , (Alow, Bhigh) , (Ahigh, Bhigh), (Ahigh, Blow)
    juce::Array<int> i_saddle;
    for (int i=0; i<simul->steadyStatesList->arraySteadyStates.size(); i++)
    {
      SteadyState sst = simul->steadyStatesList->arraySteadyStates.getUnchecked(i);
      if (!sst.isStable && !sst.isBorder)
      {
        double a = 0.;
        double b = 0.;
        for (auto & se_abund : sst.state)
        {
          if (se_abund.first->name=="A2" || se_abund.first->name=="A4" | se_abund.first->name=="A5")
            a += se_abund.second;
          if (se_abund.first->name=="B2" || se_abund.first->name=="B4" | se_abund.first->name=="B5")
            b += se_abund.second;
        }
        if (a >= abundA_low && a <= abundA_high && b >= abundB_low && b <= abundB_high)
          i_saddle.add(i);
      }
    }

    if (i_saddle.size() != 1)
    {
      return false;
    }

    // write A --> saddle --> B or reverse
    int istart = fromA2B ? iA : iB;
    int iend = fromA2B ? iB : iA;

    // retrieve steady states
    SteadyState sst_start = simul->steadyStatesList->arraySteadyStates.getUnchecked(istart);
    SteadyState sst_intermediate = simul->steadyStatesList->arraySteadyStates.getUnchecked(i_saddle.getUnchecked(0));
    SteadyState sst_end = simul->steadyStatesList->arraySteadyStates.getUnchecked(iend);

    ssts.add(sst_start);
    ssts.add(sst_intermediate);
    ssts.add(sst_end);
  }

else if (studytype == NEP2PATCH)
{
  //cout << "witeCustomIC() NEP2PATCH" << endl;
   // Bistability assumed to be true in this function, has already been checked before.
    int iAA = index2patch.indexAA; 
    int iBB = index2patch.indexBB;
    int iAB = index2patch.indexAB;
    
    if (iAA<0 || iBB<0 || iAB<0)
    {
     // cout << "flag return false" << endl;
      return false;
    }

 
    // write AA --> AB --> BB or reverse
    int istart = fromA2B ? iAA : iBB;
    int iend = fromA2B ? iBB : iAA;

    //cout << istart << " --> " << iAB << " --> " << iend << endl;

    // retrieve steady states
    SteadyState sst_start = simul->steadyStatesList->arraySteadyStates.getUnchecked(istart);
    SteadyState sst_intermediate = simul->steadyStatesList->arraySteadyStates.getUnchecked(iAB);
    SteadyState sst_end = simul->steadyStatesList->arraySteadyStates.getUnchecked(iend);

    ssts.add(sst_start);
    ssts.add(sst_intermediate);
    ssts.add(sst_end);
}

int nent = simul->entities.size();

if (ssts.size() < 2)
{
  //cout << "flag 2 return false" << endl;
  return false;
}

// write initial condition
for (auto & sst : ssts)
{
  // q ccordinate
  for (auto & pair : sst.state)
    icfile << pair.second << ",";
  // p coordinate
  for (int k=0; k<nent; k++)
  {
    string comma = k==nent-1 ? "" : ",";
    icfile << "0." << comma;
  }
  icfile << endl;
}

// close file
icfile.close();

return true;
}


void NEPModel4::launchOneGDA()
{

  simIDStartTime = Time::getMillisecondCounter();

  // set start SST and endSST of NEP according to results of steady state calculation
  // do not throw NEP if less than 4 stable steady states are found
  // set initial trajectory accordingly

  bool canContinue = false;
  int start = -1;
  int end = -1;
  SteadyStatesIndex sstIndex{-1, -1, -1};
    SteadyStates2PatchIndex sstIndex2{-1, -1, -1, -1, -1};
  if (studytype == NEP1PATCH)
  {
    canContinue = arrangeSteadyStates(sstIndex);
    start = fromA2B ? sstIndex.indexA : sstIndex.indexB;
    end = sstIndex.indexSaddle;
    //cout << "arrange steady states OK ? " << canContinue << endl;
    //canContinue = sstIndex.indexA != -1 && sstIndex.indexB != -1 && sstIndex.indexSaddle != -1;
  }
  else if (studytype == NEP2PATCH)
  {
    canContinue = arrangeSteadyStates2PATCH(sstIndex2);
    start = fromA2B ? sstIndex2.indexAA : sstIndex2.indexBB;
    end = fromA2B ? sstIndex2.indexBB : sstIndex2.indexAA;
    //canContinue = sstIndex.indexAA != -1 && sstIndex.indexBB != -1;
  }

  //cout << "Can continue ? " << canContinue << endl;

  if (canContinue)
  {      
      //end = fromA2B ?  sstIndex.indexB : sstIndex.indexA;
      
      NEP::getInstance()->sst_stable->setValue(start);
      NEP::getInstance()->sst_stable2->setValue(end);

      cout << "startSST --> endSST = " << start;
      cout << " --> " << end << endl;

      
      // 1- write function customIC for model4
      // 2- if it throws exceptions (if needed) because of failure, move back to using straightline IC 
      
      if (initialConditionNEP == 3)
      {
        NEP::getInstance()->initialConditions->setValueAtIndex(initialConditionNEP); // just make sure NEP instance sill has that value
        if (!writeCustomIC(fromA2B, sstIndex, sstIndex2))
        {
          LOGWARNING("Cannot initialize GDA with custom IC, using straight line instead");
          NEP::getInstance()->initialConditions->setValueAtIndex(0); // move back to using straight line
        }
      }
      
      
      // outputfile filename
      //outputfile = "./gda/simID-" + to_string(simID) + "_theta_" + to_string(current_theta) + "_kd_" + to_string(current_kd) + (low2high ? "_low-high" : "_high-low") + ".csv";
      outputfile = outputdir + "/simID-" + to_string(simID) + "_barr_" + to_string(current_barr) 
      + "_dG_" + to_string(current_dg);
      if (studytype == NEP2PATCH)
      {
        //std::stringstream stream;
        //stream << std::fixed << std::setprecision(6) << current_kd << endl;
        //std::string str_kd = std::format("{.6f}", current_kd); // c++ 20 only
        char c_kd[100];
        sprintf(c_kd, "%.6f", current_kd);
        outputfile += "_kd_" + std::string(c_kd);
      }
      outputfile += (fromA2B ? "_A-B.csv" : "_B-A.csv");
      NEP::getInstance()->setCustomOutputFilename(outputfile);

      // reset dtau value
      NEP::getInstance()->dtau->setValue(dtau);


      //cout << "Calling GDA start" << endl;
      // launch one gradient descent ascent
      NEP::getInstance()->startDescent->trigger();
      
  }
  else
  {
    logerrorfile << "Steady states issue for barrier = " << current_barr << ", deltaG = " << current_dg << endl;;


    saveToMetadata(false);

    // proceed manually to next theta-kd pair
    updateInternalParameters();
    proceedToNext_dGbarr();
  }
  
}



void NEPModel4::retrieveSteadyStatesFromCalculation()
{
  //cout << "--- retrieveSteadyStatesFromCalculation() ---" << endl;
  for (auto & sst : simul->steadyStatesList->arraySteadyStates)
  {
    SteadyState copySST(sst);
    Model4SteadyState m4sst;
    m4sst.steadyState = copySST;
    m4sst.barr = current_barr;
    m4sst.deltaG = current_dg;
    m4sst.kd = current_kd;
    m4sst.simID = simID;
    steadyStates.add(m4sst);
  }
}


void NEPModel4::retrieveSteadyStatesFromSimu(ConcentrationGrid & cg)
{
  //cout << "--- retrieveSteadyStatesFromSimu() ---" << endl;
  /*
  // build a steady state in the emergens format
  SteadyState sst;
  sst.isStable = true;
  sst.isBorder = false;
  sst.warning = false;
  sst.positiveEigenVal = 0; 
  sst.isPartiallyStable = false;
  sst.isDiagonalized = false;
  State state;
  for (auto& se : simul->entities)
  {
    state.add(std::make_pair(se, se->concent.getUnchecked(0)));
  }
  sst.state = state;
  */

  juce::Array<std::pair<int, float>> sst;
  for (auto & [key, val] : cg)
  {
    //cout << "key = " << key.first << "," << key.second << "\tval = " << val << endl;
    std::pair<int, float> p(key.second, val);
    sst.add(p);
  }

  //cout << "size of array conc : " << sst.size() << endl;

  // sort w.r.t sim entity ID
  std::sort(sst.begin(), sst.end(), [] (const pair<int, float>& a, const pair<int, float>& b)
  {
    return a.first < b.first;
  });

  // store in local format
  Model4SteadyState m4sst; 
  //m4sst.steadyState = sst;
  m4sst.seIDsteadyState = sst;
  m4sst.barr = current_barr;
  m4sst.deltaG = current_dg;
  m4sst.kd = current_kd;
  m4sst.simID = simID;
  
  
  if (!isSteadyStateAlreadyIn(m4sst, tempSteadyStates))
  {
  //  cout << "adding steady state !" << endl;
    tempSteadyStates.add(m4sst);
  }
  //else
  //  cout << "not adding steady state because already present !" << endl;
  

}





void NEPModel4::saveToMetadata(const bool & steadyStateOK)
{
  //std::string completename = outputdir + "/metadata.csv";
  //ofs_metadata.open(completename.c_str(), ios::ate | ios::app);

  if (!ofs_metadata.is_open())
    return;

  if (studytype == STEADYSTATES || studytype == STEADYSTATES_SIMU)
  {
    ofs_metadata << simID << "," << current_dg << "," << current_barr << "," << current_kd << "," << steadyStateOK << endl;
  }
  else
  {
    ofs_metadata << simID << "," << current_dg << "," << current_barr << "," << current_kd << "," << fromA2B;
    ofs_metadata << "," << outputfile << "," << steadyStateOK << "," << !nepHasError << endl;
  }
  
  //ofs_metadata.close();
}



void NEPModel4::saveSteadyStatesToFile()
{
  cout << "saveSteadyStatesToFile" << endl;
  ofstream out;
  outputfile = outputdir + "/steadyStates.csv";
  out.open(outputfile, ios::trunc | ios::out);

  // 1st line
  out << "simID,deltaG,barrier,kd,isStable,isBorder";
  for (auto & se : simul->entities)
  {
    out << "," << se->name;
  }
  out << std::endl;

  cout << "STEADY STATES SIZE = " << steadyStates.size() << endl;

  for (auto & m4sst : steadyStates)
  {
    out << m4sst.simID << "," << m4sst.deltaG << "," << m4sst.barr << "," << m4sst.kd << "," << m4sst.steadyState.isStable << "," << m4sst.steadyState.isBorder;
    
    if (studytype == STEADYSTATES)
    {
      for (auto & p : m4sst.steadyState.state)
        out << "," << p.second;
      out << std::endl;
    }
    else if (studytype == STEADYSTATES_SIMU)
    {
      for (auto & p : m4sst.seIDsteadyState)
        out << "," << p.second;
      out << std::endl;
    }
  }


}


void NEPModel4::updateInternalParameters()
{
  //cout << "--- updateInternalParameters() ---" << endl;
  simID++;
  fromA2B = !fromA2B;
  nepHasError = false;
  for (auto & sst : tempSteadyStates)
    steadyStates.add(sst);
  tempSteadyStates.clear();
  //cout << "updateInternalParameters(). new sst size : " << steadyStates.size() << endl;
}


void NEPModel4::loadPrecalculatedSST(const juce::String & filename)
{
  //cout << "loadPrecalculatedSST() CALLED : " << endl;

  ifstream f;
  f.open(filename.toUTF8());
  if (!f.is_open())
  {
    LOGWARNING  ("Cannot open file " + filename);
    initializationOK = false;
  } 

  // read first line and 'spot which column is barrier and which is deltaG
  std::string line;
  std::getline(f,line);
  //cout << "first line :\n" << line << endl;
  std::stringstream          lineStream(line);
  std::string                cell;

  // read first line of csv file
  juce::Array<juce::String> entityNames;
  int c=0;
  int ibarr = -1;
  int ideltaG = -1;
  int ikd = -1;
  int istable = -1;
  int iborder = -1;
  while(std::getline(lineStream,cell, ','))
  {
    //result.push_back(cell);
    //cout << cell << endl;
    if (cell == "barrier")
      ibarr = c;
    if (cell == "deltaG")
      ideltaG = c;
    if (cell == "kd")
      ikd = c;
    if (cell == "isStable")
      istable = c;
    if (cell == "isBorder")
      iborder = c;
    if (cell != "simID" && cell != "barrier" && cell != "deltaG" && cell != "isStable" && cell != "isBorder" && cell != "kd")
      entityNames.add(String(cell));
    c++;
  }

  //cout << "entity names size : " << entityNames.size() <<endl;
  //cout << "simul entities size : " << simul->entities.size() <<endl;

  if (ibarr == -1 || ideltaG == -1 || istable == -1 || iborder == -1)
  {
    LOGWARNING("One of the columns of input barrier/deltaGisStable/isBorder is not labeled correctly. Please check.");
    initializationOK = false;
    return;
  }
  if (entityNames.size() != simul->entities.size())
  {
    cout << entityNames.size() << "\t" << simul->entities.size() <<endl;
    LOGWARNING("Number of entities in precalculatedSST file does not match number of entities in model. Please check.");
    initializationOK = false;
    return;
  }
  int nCols = c;


  // clearing previous data
  bins_dg_barr.clear();
  bin_index_map.clear();

  // read rest of the file
  c=0;
  //cout << "reste of the file" << endl;
  while(std::getline(f,line))
  {
    //cout << line << endl;
    lineStream.str(line);
    lineStream.clear();
    int c2 = 0;
    double dg, barr;
    double kd = 0.; // default value, in case it would be missing in the file
    bool isStable, isBorder;
    std::vector<double> abundances;
    // read line
    while(std::getline(lineStream,cell, ','))
    {
      //result.push_back(cell);
      //cout << c2 << endl;
      if (c2 == ibarr)
      {
        barr = std::atof(cell.c_str());
      }
      else if (c2 == ideltaG)
      {
        dg = std::atof(cell.c_str());
      }
      else if (c2 == ikd)
      {
        kd = std::atof(cell.c_str());
      }
      else if (c2 == istable)
      {
        isStable = (std::atoi(cell.c_str()) != 0);
      }
      else if (c2 == iborder)
      {
        isBorder = (std::atoi(cell.c_str()) != 0);
      }
      else if (c2 == 0) // simID column, ignore
      {
      }
      else if (c2 >= nCols - entityNames.size() )
      {
        abundances.push_back(std::atof(cell.c_str()));
      }
      c2++;
    } // end while to read current line

    // create parameter pair
    Parameters p{dg, barr, kd};

    // to check whether this pair has been encountered already
    auto it = bin_index_map.find(p);
    int index;
    if (it == bin_index_map.end()) 
    {
      // new couple of parameter
      index = bins_dg_barr.size();
      bin_index_map[p] = index;
      Bin newbin;
      bins_dg_barr.add(newbin);
    } 
    else 
    {
      // Couple already met
      index = bin_index_map[p];
    }

    // get the corresponding bin
    //Bin bin = bins_dg_barr[index];

    // build seatdy states in the EmergeNS format
    SteadyState sst;
    sst.isStable = isStable;
    sst.isBorder = isBorder;
    for (int i=0; i<abundances.size(); i++)
    {
      juce::String name = entityNames[i];
      double abundance = abundances[i];
      SimEntity* se = simul->getSimEntityForName(name);
      if (se == nullptr)
      {
        LOGWARNING("Entity " + name + " not found in model. Please check precalculatedSST file.");
        initializationOK = false;
        return;
      }
      sst.state.add(std::pair<SimEntity*, double>(se, abundances[i]));
    }
    jassert(sst.state.size() == simul->entities.size());
    if (sst.state.size() != simul->entities.size())
    {
      //cout << sst.state.size() << "\t" << simul->entities.size() << endl;
      LOGWARNING("Steady state size does not match number of entities in simul.");
      initializationOK = false;
      return;
    }
    bins_dg_barr.getReference(index).stationary_states.add(sst);

    c++;
  }

  if (bin_index_map.size() !=  bins_dg_barr.size())
  {
    LOGWARNING("dg-barr bins and maps differ in size.");
    initializationOK = false;
  }
  
  
  // check
  /*
  cout << "loadPrecalculatedSST() CHECK : " << endl;
  cout << "bin index map size : " << bin_index_map.size() << endl;
  cout << "bins_dg_barr size : " << bins_dg_barr.size() << endl;
  for (auto & [para, index] : bin_index_map)
  {
    cout << para.barr << "\t" << para.deltaG << "\t" << para.kd << "\t" << index << endl;
    Bin bin = bins_dg_barr.getUnchecked(index);
    for (const auto& sst: bin.stationary_states)
    {
      cout << "steady states (" << sst.isStable << "," << sst.isBorder << ")"  << endl;
      for (const auto& se_abund : sst.state)
        cout << "\t" << se_abund.first->name << "\t" << se_abund.second << endl;  
    }
  }
  */
  



}


void NEPModel4::passSteadyStatesToSimulation()
{
  //bool success = true;
  //cout << "passSteadyStatesToSimulation()" << endl;

  Parameters p{current_dg, current_barr, current_kd};

  juce::Array<SteadyState> ssts;

  // check that parameter pair has a valid index in pre-calculated steady states
  if (bin_index_map.find(p) == bin_index_map.end())
  {
    //success = false; 
    logerrorfile << "No steady state found for simID " << simID << ", dg = " + juce::String(current_dg);
    logerrorfile << ", barrier = " + juce::String(current_barr);
    logerrorfile << " and kd = " + juce::String(current_kd) << endl;
    //LOG("No steady state found for dg = " + juce::String(current_dg) + " and barrier = " + juce::String(current_barr));
    //return;
  }
  else
  {
    // get pre-calculated steady states
    int index = bin_index_map[p];
    ssts = bins_dg_barr.getUnchecked(index).stationary_states;
  }

  simul->setSteadyStateList(ssts);

 // cout << "Passing " << ssts.size() << " steady states" << endl;
 // cout << "Passed " << simul->steadyStatesList->arraySteadyStates.size() << " steady states" << endl;

  //return success;

}



void NEPModel4::newMessage(const NEP::NEPEvent &ev)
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
      logerrorfile << " detected in gradient descent ascent for barrier = ";
      logerrorfile << current_barr << ", deltaG = " << current_dg;
      logerrorfile << (fromA2B ? ". Mode A --> B" : " Mode B --> A") << endl;
    }
  break;

    case NEP::NEPEvent::ERROR:
    {  
      string s = fromA2B ? ". Mode A --> B" : "A";
      logerrorfile << "Error in gradient descent ascent for barrier = " << current_barr << ", deltaG = " << current_dg << s << endl; 
      nepHasError = true;
    }
  break;
      
    case NEP::NEPEvent::FINISHED:
    {
      //cout << "received NEPEvent::FINISHED" << endl;
      // record metadata
      saveToMetadata(true);

      // update relevant parameters
      updateInternalParameters();

      // write exec time
      simIDEndTime = Time::getMillisecondCounter();
      logerrorfile << "simID " << simID << " executed in " << (simIDEndTime-simIDStartTime)/(1000.*3600.) << "h" << endl;
      cout << "simID " << simID << " executed in " << (simIDEndTime-simIDStartTime)/(1000.*3600.) << "h" << endl;


      // update theta and kd values
      proceedToNext_dGbarr();
    }
  break;
      
  } // end switch
}



void NEPModel4::newMessage(const Simulation::SimulationEvent &ev)
{
	switch (ev.type)
	{
	case Simulation::SimulationEvent::UPDATEPARAMS:
	{
		// launch next gradient descent ascent
    if (studytype == STEADYSTATES)
    {
      retrieveSteadyStatesFromCalculation();
      saveToMetadata(true);
      updateInternalParameters();
      proceedToNext_dGbarr();
    }
    else if (studytype == NEP1PATCH || studytype == NEP2PATCH)
    {
      launchOneGDA();
    }
  break;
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
    ConcentrationGrid cg = ev.entityValues;
    retrieveSteadyStatesFromSimu(cg);
	}
	break;

	case Simulation::SimulationEvent::FINISHED:
	{
    /*
    if (initialConditions_sst_simu.size() > 0)
    {
      //cout << "received SimulationEvent::FINISHED and proceed to next simu" << endl;
      retrieveSteadyStates();
      requestSteadyStateSimulation();
    }
      */
   // else // proceed to next dg_barr values
   // {
      //cout << "received SimulationEvent::FINISHED and proceed to next dg-barr-kd values" << endl;
      ConcentrationGrid cg = ev.entityValues;
      retrieveSteadyStatesFromSimu(cg);
      saveToMetadata(true);
      updateInternalParameters();
      proceedToNext_dGbarr();
    //}
    
	}

	} // end switch
}



/*
void NEPModel4::newMessage(const SteadyStateslist::SteadyStateEvent &ev)
{
  
  switch (ev.type)
  {   
    case SteadyStateslist::SteadyStateEvent::WILL_START:
    {
    }
  break;
      
    case SteadyStateslist::SteadyStateEvent::FINISHED:
    {
      // launch next gradient descent ascent
      launchOneGDA();
    }
  break;
      
  } // end switch
}
*/